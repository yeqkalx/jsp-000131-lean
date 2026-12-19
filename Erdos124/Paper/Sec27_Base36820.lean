import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 8, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 8, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `576` entries for the `12` smallest labels of the row; the remaining
`24` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·269 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36820

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 8, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 269

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (8, 1), (3, 2), (20, 1),
   (3, 3), (6, 2), (8, 2), (3, 4), (6, 3),
   (3, 5), (20, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (8, 1), (3, 2), (20, 1),
   (3, 3), (6, 2), (8, 2), (3, 4), (6, 3),
   (3, 5), (20, 2), (8, 3), (3, 6), (6, 4),
   (3, 7), (8, 4), (3, 8), (6, 5), (20, 3),
   (3, 9), (8, 5), (6, 6), (3, 10), (20, 4),
   (3, 11), (8, 6), (6, 7), (3, 12), (3, 13),
   (6, 8), (8, 7), (20, 5), (3, 14), (6, 9),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 844 + 269 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     559, 587, 564, 563, 1057, 565, 569, 1058, 566, 570, 608, 567,
     571, 609, 573, 601, 610, 574, 602, 611, 575, 603, 617, 605,
     614, 618, 606, 615, 619, 607, 621, 653, 1077, 622, 654, 1078,
     623, 655, 628, 627, 659, 629, 633, 665, 630, 634, 666, 631,
     635, 667, 637, 669, 678, 638, 670, 679, 639, 671, 685, 713,
     793, 686, 714, 794]
  , [     687, 715, 692, 691, 797, 693, 697, 798, 694, 698, 736, 695,
     699, 737, 701, 729, 738, 702, 730, 739, 703, 731, 745, 733,
     742, 746, 734, 743, 747, 735, 749, 829, 857, 750, 830, 858,
     751, 831, 756, 755, 861, 757, 761, 862, 758, 762, 863, 759,
     763, 1257, 765, 910, 1258, 766, 911, 884, 767, 915, 885, 889,
     921, 886, 890, 922]
  , [     887, 891, 923, 893, 925, 934, 894, 926, 935, 895, 927, 941,
     969, 1277, 942, 970, 1278, 943, 971, 948, 947, 1397, 949, 953,
     1398, 950, 954, 992, 951, 955, 993, 957, 985, 994, 958, 986,
     995, 959, 987, 1001, 989, 998, 1002, 990, 999, 1003, 991, 1005,
     2091, 1461, 1006, 2121, 1462, 1007, 1504, 1012, 1011, 1505, 1013, 1017,
     1506, 1014, 1018, 1507]
  , [     1015, 1019, 1513, 1021, 1510, 1514, 1022, 1511, 1515, 1023, 1517, 2147,
     1542, 1518, 2153, 1543, 1519, 2154, 1524, 1523, 2155, 1525, 1529, 2189,
     1526, 1530, 1556, 1527, 1531, 1557, 1533, 1570, 1558, 1534, 1571, 1559,
     1535, 1577, 1565, 1574, 1578, 1566, 1575, 1579, 1567, 1581, 1609, 2215,
     1582, 1610, 2221, 1583, 1611, 1588, 1587, 2330, 1589, 1593, 2228, 1590,
     1594, 1632, 1591, 1595]
  , [     1633, 1597, 1625, 1634, 1598, 1626, 1635, 1599, 1627, 1641, 1629, 1638,
     1642, 1630, 1639, 1643, 1631, 1645, 1677, 2279, 1646, 1678, 2285, 1647,
     1679, 1652, 1651, 1683, 1653, 1657, 1689, 1654, 1658, 1690, 1655, 1659,
     1691, 1661, 1693, 1702, 1662, 1694, 1703, 1663, 1695, 1709, 1737, 1817,
     1710, 1738, 1818, 1711, 1739, 1716, 1715, 1821, 1717, 1721, 1822, 1718,
     1722, 1760, 1719, 1723]
  , [     1761, 1725, 1753, 1762, 1726, 1754, 1763, 1727, 1755, 1769, 1757, 1766,
     1770, 1758, 1767, 1771, 1759, 1773, 1853, 1881, 1774, 1854, 1882, 1775,
     1855, 1780, 1779, 1885, 1781, 1785, 1886, 1782, 1786, 1887, 1783, 1787,
     2535, 1789, 1934, 2541, 1790, 1935, 1908, 1791, 1939, 1909, 1913, 1945,
     1910, 1914, 1946, 1911, 1915, 1947, 1917, 1949, 1958, 1918, 1950, 1959,
     1919, 1951, 1965, 1993]
  , [     2583, 1966, 1994, 2589, 1967, 1995, 1972, 1971, 2603, 1973, 1977, 2633,
     1974, 1978, 2016, 1975, 1979, 2017, 1981, 2009, 2018, 1982, 2010, 2019,
     1983, 2011, 2025, 2013, 2022, 2026, 2014, 2023, 2027, 2015, 2029, 2659,
     2623, 2030, 2665, 2653, 2031, 2666, 2036, 2035, 2667, 2037, 2041, 2701,
     2038, 2042, 2702, 2039, 2043, 2703, 2045, 2675, 2707, 2046, 2681, 2713,
     2047, 2682, 2714, 2679]
  , [     2683, 2715, 2685, 2717, 2726, 2686, 2718, 2727, 2687, 2719, 2733, 2761,
     2841, 2734, 2762, 2842, 2735, 2763, 2740, 2739, 2845, 2741, 2745, 2846,
     2742, 2746, 2784, 2743, 2747, 2785, 2749, 2777, 2786, 2750, 2778, 2787,
     2751, 2779, 2793, 2781, 2790, 2794, 2782, 2791, 2795, 2783, 2797, 2877,
     2905, 2798, 2878, 2906, 2799, 2879, 2804, 2803, 2909, 2805, 2809, 2910,
     2806, 2810, 2911, 2807]
  , [     2811, 3305, 2813, 2958, 3306, 2814, 2959, 2932, 2815, 2963, 2933, 2937,
     2969, 2934, 2938, 2970, 2935, 2939, 2971, 2941, 2973, 2982, 2942, 2974,
     2983, 2943, 2975, 2989, 3017, 3325, 2990, 3018, 3326, 2991, 3019, 2996,
     2995, 3445, 2997, 3001, 3446, 2998, 3002, 3040, 2999, 3003, 3041, 3005,
     3033, 3042, 3006, 3034, 3043, 3007, 3035, 3049, 3037, 3046, 3050, 3038,
     3047, 3051, 3039, 3053]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 576,
    maskSum lsU (getMask i) = i + 269 := by decide

theorem M_ok : ∀ i ∈ Finset.range 576,
    maskSum lsU (getMask i) = i + 269 := by
  intro i hi
  have hi' : i < 576 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 269 ≤ n → n ≤ 844 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 269), ?_⟩
  have h := M_ok (n - 269) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 269 ≤ n → n + 269 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 269 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 269 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (269 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36820
