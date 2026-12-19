import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 14, 19, 22}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 14, 19, 22}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `524` entries for the `12` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·262 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38141922

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 14, 19, 22}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 262

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (14, 1), (19, 1),
   (22, 1), (3, 3), (8, 2), (3, 4), (14, 2),
   (3, 5), (19, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (14, 1), (19, 1),
   (22, 1), (3, 3), (8, 2), (3, 4), (14, 2),
   (3, 5), (19, 2), (22, 2), (8, 3), (3, 6),
   (3, 7), (14, 3), (8, 4), (3, 8), (19, 3),
   (22, 3), (3, 9), (8, 5), (14, 4), (3, 10),
   (19, 4), (3, 11), (22, 4), (8, 6), (3, 12),
   (14, 5), (3, 13), (8, 7), (19, 5), (3, 14),
   (22, 5), (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 785 + 262 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     571, 573, 602, 604, 1036, 603, 574, 644, 619, 575, 626, 606,
     648, 627, 607, 646, 632, 623, 647, 630, 650, 652, 631, 651,
     634, 636, 660, 635, 637, 654, 1074, 664, 655, 638, 662, 775,
     639, 663, 780, 666, 668, 781, 667, 669, 720, 683, 685, 690,
     670, 783, 691, 671, 722, 696, 687, 723, 694, 796, 728, 695,
     797, 698, 700, 813]
  , [     699, 701, 730, 732, 799, 731, 702, 815, 747, 703, 754, 734,
     823, 755, 735, 828, 760, 751, 829, 758, 860, 1292, 759, 830,
     762, 764, 831, 763, 765, 904, 883, 863, 902, 766, 879, 903,
     767, 906, 908, 887, 907, 890, 892, 916, 891, 893, 910, 1211,
     920, 911, 894, 918, 1243, 895, 919, 1259, 922, 924, 1246, 923,
     925, 976, 939, 941]
  , [     946, 926, 1270, 947, 927, 978, 952, 943, 979, 950, 1275, 984,
     951, 1395, 954, 956, 1278, 955, 957, 986, 988, 1420, 987, 958,
     1402, 1003, 959, 1010, 990, 1422, 1011, 991, 1423, 1016, 1007, 2108,
     1014, 1431, 2109, 1015, 1436, 1018, 1020, 1437, 1019, 1021, 1453, 1458,
     1438, 1536, 1022, 1439, 1490, 1023, 1455, 1491, 1462, 1538, 1496, 1463,
     1539, 1466, 1468, 1544]
  , [     1467, 1469, 1498, 1500, 1552, 1499, 1470, 1546, 1515, 1471, 1522, 1502,
     1554, 1523, 1503, 1555, 1528, 1519, 1560, 1526, 1602, 1558, 1527, 1603,
     1530, 1532, 1562, 1531, 1533, 1563, 1565, 1616, 1579, 1534, 1586, 1566,
     1535, 1587, 1567, 1618, 1592, 1583, 1619, 1590, 2351, 1624, 1591, 2290,
     1594, 1596, 2291, 1595, 1597, 1626, 1628, 2365, 1627, 1598, 1668, 1643,
     1599, 1650, 1630, 1672]
  , [     1651, 1631, 1670, 1656, 1647, 1671, 1654, 1674, 1676, 1655, 1675, 1658,
     1660, 1684, 1659, 1661, 1678, 2427, 1688, 1679, 1662, 1686, 1799, 1663,
     1687, 1804, 1690, 1692, 1805, 1691, 1693, 1744, 1707, 1709, 1714, 1694,
     1807, 1715, 1695, 1746, 1720, 1711, 1747, 1718, 1820, 1752, 1719, 1821,
     1722, 1724, 1837, 1723, 1725, 1754, 1756, 1823, 1755, 1726, 1839, 1771,
     1727, 1778, 1758, 1847]
  , [     1779, 1759, 1852, 1784, 1775, 1853, 1782, 1884, 2584, 1783, 1854, 1786,
     1788, 1855, 1787, 1789, 1928, 1907, 1887, 1926, 1790, 1903, 1927, 1791,
     1930, 1932, 1911, 1931, 1914, 1916, 1940, 1915, 1917, 1934, 3077, 1944,
     1935, 1918, 1942, 2620, 1919, 1943, 2621, 1946, 1948, 3084, 1947, 1949,
     2000, 1963, 1965, 1970, 1950, 2696, 1971, 1951, 2002, 1976, 1967, 2003,
     1974, 2698, 2008, 1975]
  , [     2699, 1978, 1980, 2708, 1979, 1981, 2010, 2012, 2712, 2011, 1982, 2710,
     2027, 1983, 2034, 2014, 2714, 2035, 2015, 2715, 2040, 2031, 2731, 2038,
     2738, 2718, 2039, 2739, 2042, 2044, 2744, 2043, 2045, 2742, 2844, 2776,
     2743, 2046, 2746, 2748, 2047, 2747, 2749, 2778, 2780, 2847, 2779, 2750,
     2863, 2795, 2751, 2802, 2782, 2871, 2803, 2783, 2876, 2808, 2799, 2877,
     2806, 2908, 3340, 2807]
  , [     2878, 2810, 2812, 2879, 2811, 2813, 2952, 2931, 2911, 2950, 2814, 2927,
     2951, 2815, 2954, 2956, 2935, 2955, 2938, 2940, 2964, 2939, 2941, 2958,
     3259, 2968, 2959, 2942, 2966, 3291, 2943, 2967, 3307, 2970, 2972, 3294,
     2971, 2973, 3024, 2987, 2989, 2994, 2974, 3318, 2995, 2975, 3026, 3000,
     2991, 3027, 2998, 3323, 3032, 2999, 3443, 3002, 3004, 3326, 3003, 3005,
     3034, 3036, 3468, 3035]
  , [     3006, 3450, 3051, 3007, 3058, 3038, 3470, 3059, 3039, 3471, 3064, 3055]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 524,
    maskSum lsU (getMask i) = i + 262 := by decide

theorem M_ok : ∀ i ∈ Finset.range 524,
    maskSum lsU (getMask i) = i + 262 := by
  intro i hi
  have hi' : i < 524 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 262 ≤ n → n ≤ 785 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base38141922
