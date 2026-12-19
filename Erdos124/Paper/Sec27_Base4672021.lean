import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 7, 20, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 7, 20, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `527` entries for the `12` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·256 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4672021

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 7, 20, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 256

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (7, 1), (4, 2), (20, 1),
   (21, 1), (6, 2), (7, 2), (4, 3), (6, 3),
   (4, 4), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (7, 1), (4, 2), (20, 1),
   (21, 1), (6, 2), (7, 2), (4, 3), (6, 3),
   (4, 4), (7, 3), (20, 2), (21, 2), (4, 5),
   (6, 4), (7, 4), (4, 6), (6, 5), (20, 3),
   (21, 3), (4, 7), (7, 5), (6, 6), (4, 8),
   (7, 6), (20, 4), (21, 4), (4, 9), (6, 7),
   (7, 7), (4, 10), (6, 8), (20, 5), (21, 5),
   (4, 11), (7, 8), (6, 9)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 782 + 256 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     537, 553, 538, 540, 556, 561, 539, 541, 557, 542, 558, 563,
     565, 543, 559, 642, 585, 568, 567, 588, 593, 569, 587, 570,
     572, 590, 595, 571, 573, 591, 574, 650, 600, 599, 575, 651,
     601, 617, 602, 604, 620, 625, 603, 605, 621, 606, 622, 627,
     629, 607, 623, 666, 668, 632, 631, 667, 669, 633, 670, 634,
     636, 693, 671, 635]
  , [     637, 713, 638, 695, 716, 721, 639, 715, 698, 700, 718, 723,
     699, 701, 719, 702, 841, 728, 727, 703, 849, 729, 745, 730,
     732, 748, 753, 731, 733, 749, 734, 750, 755, 757, 735, 751,
     857, 873, 760, 759, 876, 881, 761, 861, 762, 764, 878, 883,
     763, 765, 879, 766, 924, 888, 887, 767, 925, 889, 926, 890,
     892, 949, 927, 891]
  , [     893, 969, 894, 951, 972, 977, 895, 971, 954, 956, 974, 979,
     955, 957, 975, 958, 1388, 984, 983, 959, 1274, 985, 1001, 986,
     988, 1004, 1009, 987, 989, 1005, 990, 1006, 1011, 1013, 991, 1007,
     1404, 1461, 1016, 1015, 1405, 1481, 1017, 1463, 1018, 1020, 1407, 1483,
     1019, 1021, 1486, 1022, 1467, 1469, 1487, 1023, 2169, 1496, 1495, 1471,
     2229, 1497, 1513, 1498]
  , [     1500, 1516, 1521, 1499, 1501, 1517, 1502, 1518, 1523, 1525, 1503, 1519,
     2237, 2255, 1528, 1527, 2264, 2263, 1529, 2385, 1530, 1532, 2266, 2268,
     1531, 1533, 2267, 1534, 1537, 2270, 1538, 1535, 2293, 2271, 1539, 1541,
     2409, 1542, 2295, 2412, 1544, 1543, 2397, 2298, 1545, 1568, 1546, 1548,
     1553, 1569, 1547, 1549, 1572, 1550, 1555, 1557, 1573, 1551, 1574, 2428,
     1560, 1559, 1575, 2429]
  , [     1561, 1577, 1562, 1564, 1580, 1585, 1563, 1565, 1581, 1566, 1582, 1587,
     1589, 1567, 1583, 1666, 1609, 1592, 1591, 1612, 1617, 1593, 1611, 1594,
     1596, 1614, 1619, 1595, 1597, 1615, 1598, 1674, 1624, 1623, 1599, 1675,
     1625, 1641, 1626, 1628, 1644, 1649, 1627, 1629, 1645, 1630, 1646, 1651,
     1653, 1631, 1647, 1690, 1692, 1656, 1655, 1691, 1693, 1657, 1694, 1658,
     1660, 1717, 1695, 1659]
  , [     1661, 1737, 1662, 1719, 1740, 1745, 1663, 1739, 1722, 1724, 1742, 1747,
     1723, 1725, 1743, 1726, 1865, 1752, 1751, 1727, 1873, 1753, 1769, 1754,
     1756, 1772, 1777, 1755, 1757, 1773, 1758, 1774, 1779, 1781, 1759, 1775,
     1881, 1897, 1784, 1783, 1900, 1905, 1785, 1885, 1786, 1788, 1902, 1907,
     1787, 1789, 1903, 1790, 1948, 1912, 1911, 1791, 1949, 1913, 1950, 1914,
     1916, 1973, 1951, 1915]
  , [     1917, 1993, 1918, 1975, 1996, 2001, 1919, 1995, 1978, 1980, 1998, 2003,
     1979, 1981, 1999, 1982, 2681, 2008, 2007, 1983, 2741, 2009, 2025, 2010,
     2012, 2028, 2033, 2011, 2013, 2029, 2014, 2030, 2035, 2037, 2015, 2031,
     2749, 2767, 2040, 2039, 2776, 2775, 2041, 2897, 2042, 2044, 2778, 2780,
     2043, 2045, 2779, 2046, 2797, 2782, 2798, 2047, 2805, 2783, 2799, 2905,
     2921, 2808, 2807, 2924]
  , [     2929, 2809, 2909, 2810, 2812, 2926, 2931, 2811, 2813, 2927, 2814, 2972,
     2936, 2935, 2815, 2973, 2937, 2974, 2938, 2940, 2997, 2975, 2939, 2941,
     3017, 2942, 2999, 3020, 3025, 2943, 3019, 3002, 3004, 3022, 3027, 3003,
     3005, 3023, 3006, 3436, 3032, 3031, 3007, 3322, 3033, 3049, 3034, 3036,
     3052, 3057, 3035, 3037, 3053, 3038, 3054, 3059, 3061, 3039, 3055, 3452,
     3509, 3064, 3063, 3453]
  , [     3529, 3065, 3511, 3066, 3068, 3455, 3531, 3067, 3069, 3534, 3070, 3515,
     3517, 3535, 3071]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 527,
    maskSum lsU (getMask i) = i + 256 := by decide

theorem M_ok : ∀ i ∈ Finset.range 527,
    maskSum lsU (getMask i) = i + 256 := by
  intro i hi
  have hi' : i < 527 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 256 ≤ n → n ≤ 782 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 256), ?_⟩
  have h := M_ok (n - 256) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 256 ≤ n → n + 256 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 256 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 256 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (256 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4672021
