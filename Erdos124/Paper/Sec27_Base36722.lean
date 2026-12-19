import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 7, 22}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 7, 22}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `503` entries for the `12` smallest labels of the row; the remaining
`25` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·270 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36722

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 7, 22}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 270

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (7, 1), (3, 2), (22, 1),
   (3, 3), (6, 2), (7, 2), (3, 4), (6, 3),
   (3, 5), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (7, 1), (3, 2), (22, 1),
   (3, 3), (6, 2), (7, 2), (3, 4), (6, 3),
   (3, 5), (7, 3), (22, 2), (3, 6), (6, 4),
   (3, 7), (7, 4), (3, 8), (6, 5), (22, 3),
   (7, 5), (3, 9), (6, 6), (3, 10), (7, 6),
   (3, 11), (22, 4), (6, 7), (3, 12), (7, 7),
   (3, 13), (6, 8), (3, 14), (22, 5), (7, 8),
   (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 772 + 270 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     587, 562, 564, 1057, 563, 565, 1058, 569, 566, 608, 570, 567,
     609, 571, 573, 610, 601, 574, 611, 602, 575, 617, 603, 605,
     618, 615, 606, 619, 621, 607, 662, 622, 666, 663, 623, 667,
     669, 626, 628, 670, 627, 629, 671, 633, 630, 779, 634, 631,
     1129, 635, 637, 692, 783, 638, 693, 786, 639, 694, 736, 698,
     695, 737, 699, 701]
  , [     738, 729, 702, 739, 730, 703, 745, 731, 733, 746, 743, 734,
     747, 749, 735, 815, 750, 843, 818, 751, 1206, 819, 754, 756,
     825, 755, 757, 826, 761, 758, 827, 762, 759, 857, 763, 765,
     858, 831, 766, 859, 861, 767, 871, 862, 875, 877, 863, 918,
     878, 922, 919, 879, 923, 925, 882, 884, 926, 883, 885, 927,
     889, 886, 1277, 890]
  , [     887, 1278, 891, 893, 948, 1383, 894, 949, 1389, 895, 950, 992,
     954, 951, 993, 955, 957, 994, 985, 958, 995, 986, 959, 1001,
     987, 989, 1002, 999, 990, 1003, 1005, 991, 2199, 1006, 1461, 2205,
     1007, 1462, 1504, 1010, 1012, 1505, 1011, 1013, 1506, 1017, 1014, 1507,
     1018, 1015, 1513, 1019, 1021, 1514, 1511, 1022, 1515, 1517, 1023, 2231,
     1518, 1536, 2237, 1519]
  , [     1537, 2238, 1522, 1524, 1540, 1523, 1525, 1541, 1529, 1526, 1542, 1530,
     1527, 1543, 1531, 1533, 1549, 2354, 1534, 1550, 2355, 1535, 1551, 2361,
     1568, 1554, 1556, 1569, 1555, 1557, 1570, 1561, 1558, 1571, 1562, 1559,
     1577, 1563, 1565, 1578, 1575, 1566, 1579, 1581, 1567, 1609, 1582, 2414,
     1610, 1583, 2415, 1611, 1586, 1588, 2420, 1587, 1589, 2421, 1593, 1590,
     1632, 1594, 1591, 1633]
  , [     1595, 1597, 1634, 1625, 1598, 1635, 1626, 1599, 1641, 1627, 1629, 1642,
     1639, 1630, 1643, 1645, 1631, 1686, 1646, 1690, 1687, 1647, 1691, 1693,
     1650, 1652, 1694, 1651, 1653, 1695, 1657, 1654, 1803, 1658, 1655, 2543,
     1659, 1661, 1716, 1807, 1662, 1717, 1810, 1663, 1718, 1760, 1722, 1719,
     1761, 1723, 1725, 1762, 1753, 1726, 1763, 1754, 1727, 1769, 1755, 1757,
     1770, 1767, 1758, 1771]
  , [     1773, 1759, 1839, 1774, 1867, 1842, 1775, 2583, 1843, 1778, 1780, 1849,
     1779, 1781, 1850, 1785, 1782, 1851, 1786, 1783, 1881, 1787, 1789, 1882,
     1855, 1790, 1883, 1885, 1791, 1895, 1886, 1899, 1901, 1887, 1942, 1902,
     1946, 1943, 1903, 1947, 1949, 1906, 1908, 1950, 1907, 1909, 1951, 1913,
     1910, 2654, 1914, 1911, 2655, 1915, 1917, 1972, 2711, 1918, 1973, 2717,
     1919, 1974, 2016, 1978]
  , [     1975, 2017, 1979, 1981, 2018, 2009, 1982, 2019, 2010, 1983, 2025, 2011,
     2013, 2026, 2023, 2014, 2027, 2029, 2015, 2743, 2030, 2747, 2749, 2031,
     2777, 2750, 2034, 2036, 2751, 2035, 2037, 2781, 2041, 2038, 2782, 2042,
     2039, 2783, 2043, 2045, 2891, 2866, 2046, 3254, 2867, 2047, 2804, 2873,
     2803, 2805, 2874, 2809, 2806, 2875, 2810, 2807, 2905, 2811, 2813, 2906,
     2879, 2814, 2907, 2909]
  , [     2815, 2919, 2910, 2923, 2925, 2911, 2966, 2926, 2970, 2967, 2927, 2971,
     2973, 2930, 2932, 2974, 2931, 2933, 2975, 2937, 2934, 3325, 2938, 2935,
     3326, 2939, 2941, 2996, 3431, 2942, 2997, 3437, 2943, 2998, 3040, 3002,
     2999, 3041, 3003, 3005, 3042, 3033, 3006, 3043, 3034, 3007, 3049, 3035,
     3037, 3050, 3047, 3038, 3051, 3053, 3039]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 503,
    maskSum lsU (getMask i) = i + 270 := by decide

theorem M_ok : ∀ i ∈ Finset.range 503,
    maskSum lsU (getMask i) = i + 270 := by
  intro i hi
  have hi' : i < 503 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 270 ≤ n → n ≤ 772 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 270), ?_⟩
  have h := M_ok (n - 270) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 270 ≤ n → n + 270 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 270 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 270 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (270 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36722
