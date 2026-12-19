import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 7, 20, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 7, 20, 24}` and the cutoff `k = 1` at the cap `Y = 67108864`.  The seed certificate is a
mask table with `518` entries for the `12` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·262 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4672024

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 7, 20, 24}

/-- The cap. -/
def Y : ℕ := 67108864

/-- The edge of the seed interval. -/
def E : ℕ := 262

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (7, 1), (4, 2), (20, 1),
   (24, 1), (6, 2), (7, 2), (4, 3), (6, 3),
   (4, 4), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (7, 1), (4, 2), (20, 1),
   (24, 1), (6, 2), (7, 2), (4, 3), (6, 3),
   (4, 4), (7, 3), (20, 2), (24, 2), (4, 5),
   (6, 4), (7, 4), (4, 6), (6, 5), (20, 3),
   (24, 3), (4, 7), (7, 5), (6, 6), (4, 8),
   (7, 6), (20, 4), (4, 9), (6, 7), (24, 4),
   (7, 7), (4, 10), (6, 8), (20, 5), (4, 11),
   (7, 8), (24, 5), (6, 9), (4, 12), (7, 9),
   (6, 10), (20, 6)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 13 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 13 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 13 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 13).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 779 + 262 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     539, 541, 561, 542, 555, 557, 584, 543, 563, 565, 585, 559,
     586, 588, 568, 567, 587, 589, 569, 590, 570, 572, 769, 591,
     571, 573, 600, 574, 771, 651, 601, 575, 602, 604, 617, 775,
     603, 605, 625, 606, 619, 621, 785, 607, 627, 629, 668, 623,
     787, 667, 632, 631, 670, 683, 633, 712, 634, 636, 693, 713,
     635, 637, 716, 638]
  , [     695, 715, 717, 639, 718, 698, 700, 799, 719, 699, 701, 728,
     702, 844, 824, 729, 703, 730, 732, 745, 826, 731, 733, 753,
     734, 747, 749, 830, 735, 755, 757, 831, 751, 860, 873, 760,
     759, 861, 881, 761, 875, 762, 764, 863, 883, 763, 765, 879,
     766, 923, 888, 887, 767, 939, 889, 968, 890, 892, 949, 969,
     891, 893, 972, 894]
  , [     951, 971, 973, 895, 974, 954, 956, 1343, 975, 955, 957, 984,
     958, 1373, 1393, 985, 959, 986, 988, 1001, 1395, 987, 989, 1009,
     990, 1003, 1005, 1399, 991, 1011, 1013, 1480, 1007, 1404, 1461, 1016,
     1015, 1405, 1484, 1017, 1463, 1018, 1020, 1407, 1486, 1019, 1021, 2323,
     1022, 1467, 1469, 1496, 1023, 2169, 2248, 1497, 1471, 1498, 1500, 1513,
     2173, 1499, 1501, 1521]
  , [     1502, 1515, 1517, 2254, 1503, 1523, 1525, 2255, 1519, 2237, 2264, 1528,
     1527, 2360, 2265, 1529, 2266, 1530, 1532, 2362, 2267, 1531, 1533, 2270,
     1534, 1540, 2366, 2271, 1535, 1541, 2367, 1542, 2396, 2409, 1544, 1543,
     2397, 2417, 1545, 2411, 1546, 1548, 1553, 2419, 1547, 1549, 1569, 1550,
     1555, 1557, 2423, 1551, 1571, 1573, 1560, 1559, 2428, 2485, 1561, 1575,
     1562, 1564, 1577, 2487]
  , [     1563, 1565, 1585, 1566, 1579, 1581, 1608, 1567, 1587, 1589, 1609, 1583,
     1610, 1612, 1592, 1591, 1611, 1613, 1593, 1614, 1594, 1596, 1793, 1615,
     1595, 1597, 1624, 1598, 1795, 1675, 1625, 1599, 1626, 1628, 1641, 1799,
     1627, 1629, 1649, 1630, 1643, 1645, 1809, 1631, 1651, 1653, 1692, 1647,
     1811, 1691, 1656, 1655, 1694, 1707, 1657, 1736, 1658, 1660, 1717, 1737,
     1659, 1661, 1740, 1662]
  , [     1719, 1739, 1741, 1663, 1742, 1722, 1724, 1823, 1743, 1723, 1725, 1752,
     1726, 1868, 1848, 1753, 1727, 1754, 1756, 1769, 1850, 1755, 1757, 1777,
     1758, 1771, 1773, 1854, 1759, 1779, 1781, 1855, 1775, 1884, 1897, 1784,
     1783, 1885, 1905, 1785, 1899, 1786, 1788, 1887, 1907, 1787, 1789, 1903,
     1790, 1947, 1912, 1911, 1791, 1963, 1913, 1992, 1914, 1916, 1973, 1993,
     1915, 1917, 1996, 1918]
  , [     1975, 1995, 1997, 1919, 1998, 1978, 1980, 2835, 1999, 1979, 1981, 2008,
     1982, 2681, 2760, 2009, 1983, 2010, 2012, 2025, 2685, 2011, 2013, 2033,
     2014, 2027, 2029, 2766, 2015, 2035, 2037, 2767, 2031, 2749, 2776, 2040,
     2039, 2872, 2777, 2041, 2778, 2042, 2044, 2874, 2779, 2043, 2045, 2782,
     2046, 2797, 2878, 2783, 2047, 2805, 2879, 2799, 2908, 2921, 2808, 2807,
     2909, 2929, 2809, 2923]
  , [     2810, 2812, 2911, 2931, 2811, 2813, 2927, 2814, 2971, 2936, 2935, 2815,
     2987, 2937, 3016, 2938, 2940, 2997, 3017, 2939, 2941, 3020, 2942, 2999,
     3019, 3021, 2943, 3022, 3002, 3004, 3391, 3023, 3003, 3005, 3032, 3006,
     3421, 3441, 3033, 3007, 3034, 3036, 3049, 3443, 3035, 3037, 3057, 3038,
     3051, 3053, 3447, 3039, 3059, 3061, 3528, 3055, 3452, 3509, 3064, 3063,
     3453, 3532, 3065, 3511]
  , [     3066, 3068, 3455, 3534, 3067, 3069]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 518,
    maskSum lsU (getMask i) = i + 262 := by decide

theorem M_ok : ∀ i ∈ Finset.range 518,
    maskSum lsU (getMask i) = i + 262 := by
  intro i hi
  have hi' : i < 518 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 262 ≤ n → n ≤ 779 → ∃ m, maskSum lsU m = n := by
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
      (67108864 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4672024
