import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 10, 16, 18, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 10, 16, 18, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `619` entries for the `12` smallest labels of the row; the remaining
`25` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·245 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base310161821

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 10, 16, 18, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 245

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (16, 1), (18, 1),
   (21, 1), (3, 3), (3, 4), (10, 2), (3, 5),
   (16, 2), (18, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (16, 1), (18, 1),
   (21, 1), (3, 3), (3, 4), (10, 2), (3, 5),
   (16, 2), (18, 2), (21, 2), (3, 6), (10, 3),
   (3, 7), (16, 3), (18, 3), (3, 8), (21, 3),
   (10, 4), (3, 9), (3, 10), (16, 4), (10, 5),
   (18, 4), (3, 11), (21, 4), (3, 12), (10, 6),
   (16, 5), (3, 13), (18, 5), (21, 5), (3, 14),
   (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 863 + 245 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     442, 444, 496, 443, 445, 497, 474, 476, 516, 475, 446, 498,
     491, 447, 499, 501, 478, 518, 504, 479, 519, 502, 495, 522,
     503, 530, 523, 506, 508, 533, 507, 509, 536, 526, 578, 534,
     527, 510, 535, 1035, 511, 538, 540, 592, 539, 541, 562, 555,
     557, 563, 565, 542, 594, 568, 543, 595, 566, 559, 611, 567,
     590, 1069, 570, 572]
  , [     624, 571, 573, 625, 602, 604, 1071, 603, 574, 626, 619, 575,
     627, 629, 606, 640, 632, 607, 641, 630, 623, 1086, 631, 1131,
     642, 634, 636, 643, 635, 637, 1119, 648, 1142, 656, 646, 638,
     657, 647, 639, 673, 650, 652, 658, 651, 653, 659, 661, 773,
     675, 664, 654, 706, 662, 655, 688, 663, 775, 689, 666, 668,
     720, 667, 669, 690]
  , [     683, 685, 691, 693, 670, 722, 696, 671, 723, 694, 687, 739,
     695, 718, 796, 698, 700, 752, 699, 701, 753, 730, 732, 798,
     731, 702, 754, 747, 703, 755, 757, 734, 846, 760, 735, 828,
     758, 751, 829, 759, 858, 860, 762, 764, 830, 763, 765, 831,
     883, 885, 862, 896, 766, 863, 897, 767, 879, 1342, 887, 1277,
     898, 890, 892, 899]
  , [     891, 893, 1375, 904, 1279, 912, 902, 894, 913, 903, 895, 929,
     906, 908, 914, 907, 909, 915, 917, 1414, 931, 920, 910, 962,
     918, 911, 944, 919, 1419, 945, 922, 924, 976, 923, 925, 946,
     939, 941, 947, 949, 926, 978, 952, 927, 979, 950, 943, 995,
     951, 974, 1453, 954, 956, 1008, 955, 957, 1009, 986, 988, 1455,
     987, 958, 1010, 1003]
  , [     959, 1011, 1013, 990, 1469, 1016, 991, 1500, 1014, 1007, 1470, 1015,
     1515, 1471, 1018, 1020, 1502, 1019, 1021, 1503, 1543, 1526, 1519, 1546,
     1022, 1554, 1547, 1023, 1532, 1557, 1531, 1533, 1560, 1550, 1602, 1558,
     1551, 1534, 1559, 2446, 1535, 1562, 1564, 1616, 1563, 1565, 1586, 1579,
     1581, 1587, 1589, 1566, 1618, 1592, 1567, 1619, 1590, 1583, 1635, 1591,
     1614, 2515, 1594, 1596]
  , [     1648, 1595, 1597, 1649, 1626, 1628, 2544, 1627, 1598, 1650, 1643, 1599,
     1651, 1653, 1630, 1664, 1656, 1631, 1665, 1654, 1647, 2566, 1655, 2527,
     1666, 1658, 1660, 1667, 1659, 1661, 2571, 1672, 2556, 1680, 1670, 1662,
     1681, 1671, 1663, 1697, 1674, 1676, 1682, 1675, 1677, 1683, 1685, 1797,
     1699, 1688, 1678, 1730, 1686, 1679, 1712, 1687, 1799, 1713, 1690, 1692,
     1744, 1691, 1693, 1714]
  , [     1707, 1709, 1715, 1717, 1694, 1746, 1720, 1695, 1747, 1718, 1711, 1763,
     1719, 1742, 1820, 1722, 1724, 1776, 1723, 1725, 1777, 1754, 1756, 1822,
     1755, 1726, 1778, 1771, 1727, 1779, 1781, 1758, 1870, 1784, 1759, 1852,
     1782, 1775, 1853, 1783, 1882, 1884, 1786, 1788, 1854, 1787, 1789, 1855,
     1907, 1909, 1886, 1920, 1790, 1887, 1921, 1791, 1903, 2703, 1911, 2711,
     1922, 1914, 1916, 1923]
  , [     1915, 1917, 2717, 1928, 2731, 1936, 1926, 1918, 1937, 1927, 1919, 1953,
     1930, 1932, 1938, 1931, 1933, 1939, 1941, 2746, 1955, 1944, 1934, 1986,
     1942, 1935, 1968, 1943, 2779, 1969, 1946, 1948, 2000, 1947, 1949, 1970,
     1963, 1965, 1971, 1973, 1950, 2002, 1976, 1951, 2003, 1974, 1967, 2019,
     1975, 1998, 2813, 1978, 1980, 2032, 1979, 1981, 2033, 2010, 2012, 2815,
     2011, 1982, 2034, 2027]
  , [     1983, 2035, 2037, 2014, 2939, 2040, 2015, 2952, 2038, 2031, 2950, 2039,
     2961, 2951, 2042, 2044, 2954, 2043, 2045, 2955, 2957, 2963, 2965, 3462,
     2046, 2968, 2958, 2047, 2966, 2959, 2992, 2967, 3467, 2993, 2970, 2972,
     3024, 2971, 2973, 2994, 2987, 2989, 2995, 2997, 2974, 3026, 3000, 2975,
     3027, 2998, 2991, 3043, 2999, 3022, 3501, 3002, 3004, 3056, 3003, 3005,
     3057, 3034, 3036, 3503]
  , [     3035, 3006, 3058, 3051, 3007, 3059, 3061, 3038, 3517, 3064, 3039, 3548,
     3062, 3055, 3518, 3063, 3563, 3519, 3066, 3068, 3550, 3067, 3069, 3551,
     3591, 3574, 3567, 3594, 3070, 3602, 3595, 3071, 3580, 3605, 3579, 3581,
     3608, 3598, 3650, 3606, 3599, 3582, 3607]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 619,
    maskSum lsU (getMask i) = i + 245 := by decide

theorem M_ok : ∀ i ∈ Finset.range 619,
    maskSum lsU (getMask i) = i + 245 := by
  intro i hi
  have hi' : i < 619 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 245 ≤ n → n ≤ 863 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 245), ?_⟩
  have h := M_ok (n - 245) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 245 ≤ n → n + 245 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 245 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 245 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (245 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base310161821
