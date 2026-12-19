import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 19, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 19, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `574` entries for the `12` smallest labels of the row; the remaining
`24` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·265 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341920

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 19, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 265

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (4, 2), (19, 1),
   (20, 1), (3, 3), (4, 3), (3, 4), (3, 5),
   (4, 4), (19, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (4, 2), (19, 1),
   (20, 1), (3, 3), (4, 3), (3, 4), (3, 5),
   (4, 4), (19, 2), (20, 2), (3, 6), (4, 5),
   (3, 7), (4, 6), (3, 8), (19, 3), (20, 3),
   (4, 7), (3, 9), (3, 10), (4, 8), (19, 4),
   (20, 4), (3, 11), (4, 9), (3, 12), (4, 10),
   (3, 13), (19, 5), (20, 5), (4, 11), (3, 14),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 838 + 265 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     529, 523, 546, 524, 531, 547, 525, 526, 577, 533, 527, 550,
     579, 535, 551, 1058, 537, 538, 554, 1037, 539, 555, 540, 556,
     563, 541, 542, 558, 587, 543, 559, 595, 611, 567, 590, 1052,
     569, 570, 614, 1054, 571, 615, 572, 601, 602, 573, 574, 603,
     619, 575, 620, 627, 605, 606, 622, 646, 607, 623, 647, 768,
     631, 649, 650, 633]
  , [     634, 651, 674, 635, 659, 636, 653, 654, 637, 638, 655, 678,
     639, 663, 679, 778, 665, 666, 682, 802, 667, 683, 668, 684,
     691, 669, 670, 686, 715, 671, 687, 723, 739, 695, 718, 810,
     697, 698, 742, 796, 699, 743, 700, 729, 730, 701, 702, 731,
     747, 703, 748, 755, 733, 734, 750, 870, 735, 751, 871, 828,
     759, 858, 829, 761]
  , [     762, 875, 831, 763, 883, 764, 862, 878, 765, 766, 879, 903,
     767, 887, 905, 906, 889, 890, 907, 930, 891, 915, 892, 909,
     910, 893, 894, 911, 934, 895, 919, 935, 1442, 921, 922, 938,
     1421, 923, 939, 924, 940, 947, 925, 926, 942, 971, 927, 943,
     979, 995, 951, 974, 1436, 953, 954, 998, 1438, 955, 999, 956,
     985, 986, 957, 958]
  , [     987, 1003, 959, 1004, 1011, 989, 990, 1006, 1468, 991, 1007, 1469,
     1470, 1015, 1515, 1471, 1017, 1018, 1501, 1502, 1019, 2259, 1020, 1519,
     2254, 1021, 1022, 2234, 2278, 1023, 1530, 2279, 2236, 1531, 2266, 1532,
     2238, 2267, 1533, 1534, 2284, 2291, 1535, 2270, 2286, 1537, 1538, 2287,
     2407, 1539, 2295, 1540, 2365, 2297, 1541, 1542, 2367, 2299, 1543, 2300,
     2398, 1545, 1546, 2302]
  , [     1553, 1547, 1570, 1548, 1555, 1571, 1549, 1550, 1601, 1557, 1551, 1574,
     1603, 1559, 1575, 2429, 1561, 1562, 1578, 2431, 1563, 1579, 1564, 1580,
     1587, 1565, 1566, 1582, 1611, 1567, 1583, 1619, 1635, 1591, 1614, 2507,
     1593, 1594, 1638, 2531, 1595, 1639, 1596, 1625, 1626, 1597, 1598, 1627,
     1643, 1599, 1644, 1651, 1629, 1630, 1646, 1670, 1631, 1647, 1671, 1792,
     1655, 1673, 1674, 1657]
  , [     1658, 1675, 1698, 1659, 1683, 1660, 1677, 1678, 1661, 1662, 1679, 1702,
     1663, 1687, 1703, 1802, 1689, 1690, 1706, 1826, 1691, 1707, 1692, 1708,
     1715, 1693, 1694, 1710, 1739, 1695, 1711, 1747, 1763, 1719, 1742, 1834,
     1721, 1722, 1766, 1820, 1723, 1767, 1724, 1753, 1754, 1725, 1726, 1755,
     1771, 1727, 1772, 1779, 1757, 1758, 1774, 1894, 1759, 1775, 1895, 1852,
     1783, 1882, 1853, 1785]
  , [     1786, 1899, 1855, 1787, 1907, 1788, 1886, 1902, 1789, 1790, 1903, 1927,
     1791, 1911, 1929, 1930, 1913, 1914, 1931, 1954, 1915, 1939, 1916, 1933,
     1934, 1917, 1918, 1935, 1958, 1919, 1943, 1959, 2694, 1945, 1946, 1962,
     2816, 1947, 1963, 1948, 1964, 1971, 1949, 1950, 1966, 1995, 1951, 1967,
     2003, 2019, 1975, 1998, 2726, 1977, 1978, 2022, 2826, 1979, 2023, 1980,
     2009, 2010, 1981, 1982]
  , [     2011, 2027, 1983, 2028, 2035, 2013, 2014, 2030, 2771, 2015, 2031, 2766,
     2858, 2039, 2746, 2790, 2041, 2042, 2791, 2748, 2043, 2778, 2044, 2750,
     2779, 2045, 2046, 2796, 2803, 2047, 2782, 2798, 2918, 2783, 2799, 2919,
     2876, 2807, 2906, 2877, 2809, 2810, 2923, 2879, 2811, 2931, 2812, 2910,
     2926, 2813, 2814, 2927, 2951, 2815, 2935, 2953, 2954, 2937, 2938, 2955,
     2978, 2939, 2963, 2940]
  , [     2957, 2958, 2941, 2942, 2959, 2982, 2943, 2967, 2983, 3490, 2969, 2970,
     2986, 3469, 2971, 2987, 2972, 2988, 2995, 2973, 2974, 2990, 3019, 2975,
     2991, 3027, 3043, 2999, 3022, 3484, 3001, 3002, 3046, 3486, 3003, 3047,
     3004, 3033, 3034, 3005, 3006, 3035, 3051, 3007, 3052, 3059, 3037, 3038,
     3054, 3516, 3039, 3055, 3517, 3518, 3063, 3563, 3519, 3065, 3066, 3549,
     3550, 3067]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 574,
    maskSum lsU (getMask i) = i + 265 := by decide

theorem M_ok : ∀ i ∈ Finset.range 574,
    maskSum lsU (getMask i) = i + 265 := by
  intro i hi
  have hi' : i < 574 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 265 ≤ n → n ≤ 838 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 265), ?_⟩
  have h := M_ok (n - 265) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 265 ≤ n → n + 265 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 265 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 265 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (265 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base341920
