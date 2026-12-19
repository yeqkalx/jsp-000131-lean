import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 21, 22}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 21, 22}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `664` entries for the `12` smallest labels of the row; the remaining
`24` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·262 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base342122

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 21, 22}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 262

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (4, 2), (21, 1),
   (22, 1), (3, 3), (4, 3), (3, 4), (3, 5),
   (4, 4), (21, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (4, 2), (21, 1),
   (22, 1), (3, 3), (4, 3), (3, 4), (3, 5),
   (4, 4), (21, 2), (22, 2), (3, 6), (4, 5),
   (3, 7), (4, 6), (3, 8), (21, 3), (22, 3),
   (4, 7), (3, 9), (3, 10), (4, 8), (3, 11),
   (21, 4), (22, 4), (4, 9), (3, 12), (4, 10),
   (3, 13), (21, 5), (4, 11), (3, 14), (22, 5),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 925 + 262 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     521, 522, 528, 544, 523, 529, 524, 546, 576, 525, 526, 532,
     548, 527, 533, 534, 550, 580, 535, 551, 581, 537, 538, 554,
     560, 539, 555, 540, 556, 592, 541, 542, 558, 564, 543, 559,
     565, 566, 596, 612, 567, 597, 598, 569, 570, 599, 615, 571,
     601, 572, 618, 624, 573, 574, 604, 620, 575, 605, 606, 622,
     628, 607, 623, 629]
  , [     630, 650, 656, 631, 651, 657, 633, 634, 704, 653, 635, 660,
     636, 655, 661, 637, 638, 708, 663, 639, 709, 665, 666, 682,
     688, 667, 683, 668, 684, 720, 669, 670, 686, 692, 671, 687,
     693, 694, 724, 740, 695, 725, 726, 697, 698, 727, 743, 699,
     729, 700, 746, 752, 701, 702, 732, 748, 703, 733, 734, 750,
     756, 735, 751, 757]
  , [     758, 857, 828, 759, 880, 829, 761, 762, 876, 831, 763, 862,
     764, 884, 863, 765, 766, 886, 906, 767, 887, 907, 913, 889,
     890, 960, 909, 891, 916, 892, 911, 917, 893, 894, 964, 919,
     895, 965, 921, 922, 938, 944, 923, 939, 924, 940, 976, 925,
     926, 942, 948, 927, 943, 949, 950, 980, 996, 951, 981, 982,
     953, 954, 983, 999]
  , [     955, 985, 956, 1002, 1008, 957, 958, 988, 1004, 959, 989, 990,
     1006, 1012, 991, 1007, 1013, 1014, 1469, 1470, 1015, 1516, 1471, 1017,
     1018, 1518, 1524, 1019, 1519, 1020, 1526, 2075, 1021, 1022, 2092, 2128,
     1023, 1530, 2094, 2100, 1531, 2095, 1532, 2102, 2132, 1533, 1534, 2133,
     1537, 1535, 2106, 2135, 1539, 2107, 1540, 2108, 2154, 1541, 1542, 2110,
     2140, 1543, 2111, 2141]
  , [     1545, 1546, 1552, 1568, 1547, 1553, 1548, 1570, 1600, 1549, 1550, 1556,
     1572, 1551, 1557, 1558, 1574, 1604, 1559, 1575, 1605, 1561, 1562, 1578,
     1584, 1563, 1579, 1564, 1580, 1616, 1565, 1566, 1582, 1588, 1567, 1583,
     1589, 1590, 1620, 1636, 1591, 1621, 1622, 1593, 1594, 1623, 1639, 1595,
     1625, 1596, 1642, 1648, 1597, 1598, 1628, 1644, 1599, 1629, 1630, 1646,
     1652, 1631, 1647, 1653]
  , [     1654, 1674, 1680, 1655, 1675, 1681, 1657, 1658, 1728, 1677, 1659, 1684,
     1660, 1679, 1685, 1661, 1662, 1732, 1687, 1663, 1733, 1689, 1690, 1706,
     1712, 1691, 1707, 1692, 1708, 1744, 1693, 1694, 1710, 1716, 1695, 1711,
     1717, 1718, 1748, 1764, 1719, 1749, 1750, 1721, 1722, 1751, 1767, 1723,
     1753, 1724, 1770, 1776, 1725, 1726, 1756, 1772, 1727, 1757, 1758, 1774,
     1780, 1759, 1775, 1781]
  , [     1782, 1881, 1852, 1783, 1904, 1853, 1785, 1786, 1900, 1855, 1787, 1886,
     1788, 1908, 1887, 1789, 1790, 1910, 1930, 1791, 1911, 1931, 1937, 1913,
     1914, 1984, 1933, 1915, 1940, 1916, 1935, 1941, 1917, 1918, 1988, 1943,
     1919, 1989, 1945, 1946, 1962, 1968, 1947, 1963, 1948, 1964, 2000, 1949,
     1950, 1966, 1972, 1951, 1967, 1973, 1974, 2004, 2020, 1975, 2005, 2006,
     1977, 1978, 2007, 2023]
  , [     1979, 2009, 1980, 2026, 2032, 1981, 1982, 2012, 2028, 1983, 2013, 2014,
     2030, 2036, 2015, 2031, 2037, 2038, 2587, 2603, 2039, 2604, 2640, 2041,
     2042, 2606, 2612, 2043, 2607, 2044, 2614, 2644, 2045, 2046, 2645, 2646,
     2047, 2618, 2647, 2663, 2619, 2649, 2620, 2666, 2672, 2621, 2622, 2652,
     2668, 2623, 2653, 2654, 2670, 2676, 2655, 2671, 2677, 2678, 2698, 2704,
     2679, 2699, 2705, 2681]
  , [     2682, 2752, 2701, 2683, 2708, 2684, 2703, 2709, 2685, 2686, 2756, 2711,
     2687, 2757, 2713, 2714, 2730, 2736, 2715, 2731, 2716, 2732, 2768, 2717,
     2718, 2734, 2740, 2719, 2735, 2741, 2742, 2772, 2788, 2743, 2773, 2774,
     2745, 2746, 2775, 2791, 2747, 2777, 2748, 2794, 2800, 2749, 2750, 2780,
     2796, 2751, 2781, 2782, 2798, 2804, 2783, 2799, 2805, 2806, 2905, 2876,
     2807, 2928, 2877, 2809]
  , [     2810, 2924, 2879, 2811, 2910, 2812, 2932, 2911, 2813, 2814, 2934, 2954,
     2815, 2935, 2955, 2961, 2937, 2938, 3008, 2957, 2939, 2964, 2940, 2959,
     2965, 2941, 2942, 3012, 2967, 2943, 3013, 2969, 2970, 2986, 2992, 2971,
     2987, 2972, 2988, 3024, 2973, 2974, 2990, 2996, 2975, 2991, 2997, 2998,
     3028, 3044, 2999, 3029, 3030, 3001, 3002, 3031, 3047, 3003, 3033, 3004,
     3050, 3056, 3005, 3006]
  , [     3036, 3052, 3007, 3037, 3038, 3054, 3060, 3039, 3055, 3061, 3062, 3517,
     3518, 3063, 3564, 3519, 3065, 3066, 3566, 3572, 3067, 3567, 3068, 3574]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 664,
    maskSum lsU (getMask i) = i + 262 := by decide

theorem M_ok : ∀ i ∈ Finset.range 664,
    maskSum lsU (getMask i) = i + 262 := by
  intro i hi
  have hi' : i < 664 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 262 ≤ n → n ≤ 925 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base342122
