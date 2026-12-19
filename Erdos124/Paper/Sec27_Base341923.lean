import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 19, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 19, 23}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `545` entries for the `12` smallest labels of the row; the remaining
`24` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·281 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341923

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 19, 23}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 281

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (4, 2), (19, 1),
   (23, 1), (3, 3), (4, 3), (3, 4), (3, 5),
   (4, 4), (19, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (4, 2), (19, 1),
   (23, 1), (3, 3), (4, 3), (3, 4), (3, 5),
   (4, 4), (19, 2), (23, 2), (3, 6), (4, 5),
   (3, 7), (4, 6), (3, 8), (19, 3), (23, 3),
   (4, 7), (3, 9), (3, 10), (4, 8), (19, 4),
   (3, 11), (4, 9), (23, 4), (3, 12), (4, 10),
   (3, 13), (19, 5), (4, 11), (3, 14), (23, 5),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 825 + 281 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     537, 538, 582, 1037, 539, 554, 540, 561, 555, 541, 542, 563,
     587, 543, 558, 595, 565, 559, 590, 611, 567, 591, 1053, 569,
     570, 614, 640, 571, 602, 572, 642, 603, 573, 574, 625, 619,
     575, 606, 627, 646, 607, 622, 647, 629, 623, 649, 650, 631,
     657, 651, 633, 634, 659, 674, 635, 654, 636, 661, 655, 637,
     638, 663, 678, 639]
  , [     665, 666, 710, 1147, 667, 682, 668, 689, 683, 669, 670, 691,
     715, 671, 686, 723, 693, 687, 718, 739, 695, 719, 810, 697,
     698, 742, 797, 699, 730, 700, 799, 731, 701, 702, 753, 747,
     703, 734, 755, 1309, 735, 750, 870, 757, 751, 858, 828, 759,
     859, 829, 761, 762, 875, 831, 763, 883, 764, 863, 878, 765,
     766, 879, 905, 767]
  , [     887, 913, 907, 889, 890, 915, 930, 891, 910, 892, 917, 911,
     893, 894, 919, 934, 895, 921, 922, 966, 1403, 923, 938, 924,
     945, 939, 925, 926, 947, 971, 927, 942, 979, 949, 943, 974,
     995, 951, 975, 1437, 953, 954, 998, 1439, 955, 986, 956, 1455,
     987, 957, 958, 1009, 1003, 959, 990, 1011, 2246, 991, 1006, 1468,
     1013, 1007, 1469, 1470]
  , [     1015, 1515, 1471, 1017, 1018, 2259, 1503, 1019, 2254, 1020, 1519, 2255,
     1021, 1022, 2234, 2278, 1023, 1530, 2266, 2236, 1531, 2267, 1532, 2238,
     2289, 1533, 1534, 2270, 2291, 1535, 1538, 2286, 2406, 1539, 2287, 1540,
     2364, 2295, 1541, 1542, 2297, 2298, 1543, 2367, 2299, 1545, 1546, 2399,
     1553, 1547, 2302, 1548, 1555, 1570, 1549, 1550, 1571, 1557, 1551, 2451,
     1603, 1559, 1574, 2428]
  , [     1561, 1562, 1606, 2430, 1563, 1578, 1564, 1585, 1579, 1565, 1566, 1587,
     1611, 1567, 1582, 1619, 1589, 1583, 1614, 1635, 1591, 1615, 2515, 1593,
     1594, 1638, 1664, 1595, 1626, 1596, 1666, 1627, 1597, 1598, 1649, 1643,
     1599, 1630, 1651, 1670, 1631, 1646, 1671, 1653, 1647, 1673, 1674, 1655,
     1681, 1675, 1657, 1658, 1683, 1698, 1659, 1678, 1660, 1685, 1679, 1661,
     1662, 1687, 1702, 1663]
  , [     1689, 1690, 1734, 2558, 1691, 1706, 1692, 1713, 1707, 1693, 1694, 1715,
     1739, 1695, 1710, 1747, 1717, 1711, 1742, 1763, 1719, 1743, 1834, 1721,
     1722, 1766, 1821, 1723, 1754, 1724, 1823, 1755, 1725, 1726, 1777, 1771,
     1727, 1758, 1779, 2598, 1759, 1774, 1894, 1781, 1775, 1882, 1852, 1783,
     1883, 1853, 1785, 1786, 1899, 1855, 1787, 1907, 1788, 1887, 1902, 1789,
     1790, 1903, 1929, 1791]
  , [     1911, 1937, 1931, 1913, 1914, 1939, 1954, 1915, 1934, 1916, 1941, 1935,
     1917, 1918, 1943, 1958, 1919, 1945, 1946, 1990, 2677, 1947, 1962, 1948,
     1969, 1963, 1949, 1950, 1971, 1995, 1951, 1966, 2003, 1973, 1967, 1998,
     2019, 1975, 1999, 2726, 1977, 1978, 2022, 2758, 1979, 2010, 1980, 2716,
     2011, 1981, 1982, 2033, 2027, 1983, 2014, 2035, 2771, 2015, 2030, 2766,
     2037, 2031, 2767, 2858]
  , [     2039, 2746, 2790, 2041, 2042, 2778, 2748, 2043, 2779, 2044, 2750, 2801,
     2045, 2046, 2782, 2803, 2047, 2783, 2798, 2918, 2805, 2799, 2906, 2876,
     2807, 2907, 2877, 2809, 2810, 2923, 2879, 2811, 2931, 2812, 2911, 2926,
     2813, 2814, 2927, 2953, 2815, 2935, 2961, 2955, 2937, 2938, 2963, 2978,
     2939, 2958, 2940, 2965, 2959, 2941, 2942, 2967, 2982, 2943, 2969, 2970,
     3014, 3451, 2971, 2986]
  , [     2972, 2993, 2987, 2973, 2974, 2995, 3019, 2975, 2990, 3027, 2997, 2991,
     3022, 3043, 2999, 3023, 3485, 3001, 3002, 3046, 3487, 3003, 3034, 3004,
     3503, 3035, 3005, 3006, 3057, 3051, 3007, 3038, 3059]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 545,
    maskSum lsU (getMask i) = i + 281 := by decide

theorem M_ok : ∀ i ∈ Finset.range 545,
    maskSum lsU (getMask i) = i + 281 := by
  intro i hi
  have hi' : i < 545 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 281 ≤ n → n ≤ 825 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base341923
