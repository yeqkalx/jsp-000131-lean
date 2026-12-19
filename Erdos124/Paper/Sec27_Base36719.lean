import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 7, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 7, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `506` entries for the `12` smallest labels of the row; the remaining
`25` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·267 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36719

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 7, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 267

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (7, 1), (3, 2), (19, 1),
   (3, 3), (6, 2), (7, 2), (3, 4), (6, 3),
   (3, 5), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (7, 1), (3, 2), (19, 1),
   (3, 3), (6, 2), (7, 2), (3, 4), (6, 3),
   (3, 5), (7, 3), (19, 2), (3, 6), (6, 4),
   (3, 7), (7, 4), (3, 8), (19, 3), (6, 5),
   (7, 5), (3, 9), (6, 6), (3, 10), (7, 6),
   (19, 4), (3, 11), (6, 7), (3, 12), (7, 7),
   (3, 13), (6, 8), (19, 5), (3, 14), (7, 8),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 772 + 267 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     586, 559, 564, 587, 563, 565, 1057, 569, 566, 1058, 570, 567,
     608, 571, 573, 609, 601, 574, 610, 602, 575, 611, 603, 605,
     617, 614, 606, 618, 615, 607, 619, 621, 666, 663, 622, 667,
     669, 623, 628, 670, 627, 629, 671, 633, 630, 778, 634, 631,
     779, 635, 637, 692, 715, 638, 693, 783, 639, 694, 787, 698,
     695, 736, 699, 701]
  , [     737, 729, 702, 738, 730, 703, 739, 731, 733, 745, 742, 734,
     746, 743, 735, 747, 749, 842, 815, 750, 843, 819, 751, 756,
     825, 755, 757, 826, 761, 758, 827, 762, 759, 857, 763, 765,
     858, 831, 766, 859, 861, 767, 870, 862, 874, 871, 863, 875,
     877, 922, 919, 878, 923, 925, 879, 884, 926, 883, 885, 927,
     889, 886, 1277, 890]
  , [     887, 1278, 891, 893, 948, 971, 894, 949, 1383, 895, 950, 1389,
     954, 951, 992, 955, 957, 993, 985, 958, 994, 986, 959, 995,
     987, 989, 1001, 998, 990, 1002, 999, 991, 1003, 1005, 1461, 2205,
     1006, 1462, 2206, 1007, 1012, 1504, 1011, 1013, 1505, 1017, 1014, 1506,
     1018, 1015, 1507, 1019, 1021, 1513, 1510, 1022, 1514, 1511, 1023, 1515,
     1517, 2235, 2237, 1518]
  , [     1536, 2238, 1519, 1524, 2239, 1523, 1525, 1540, 1529, 1526, 1541, 1530,
     1527, 1542, 1531, 1533, 1543, 2351, 1534, 1549, 2355, 1535, 1550, 2361,
     2291, 1551, 1556, 1568, 1555, 1557, 1569, 1561, 1558, 1570, 1562, 1559,
     1571, 1563, 1565, 1577, 1574, 1566, 1578, 1575, 1567, 1579, 1581, 2413,
     1609, 1582, 2414, 1610, 1583, 1588, 1611, 1587, 1589, 2421, 1593, 1590,
     2422, 1594, 1591, 1632]
  , [     1595, 1597, 1633, 1625, 1598, 1634, 1626, 1599, 1635, 1627, 1629, 1641,
     1638, 1630, 1642, 1639, 1631, 1643, 1645, 1690, 1687, 1646, 1691, 1693,
     1647, 1652, 1694, 1651, 1653, 1695, 1657, 1654, 1802, 1658, 1655, 1803,
     1659, 1661, 1716, 1739, 1662, 1717, 1807, 1663, 1718, 1811, 1722, 1719,
     1760, 1723, 1725, 1761, 1753, 1726, 1762, 1754, 1727, 1763, 1755, 1757,
     1769, 1766, 1758, 1770]
  , [     1767, 1759, 1771, 1773, 1866, 1839, 1774, 1867, 1843, 1775, 1780, 1849,
     1779, 1781, 1850, 1785, 1782, 1851, 1786, 1783, 1881, 1787, 1789, 1882,
     1855, 1790, 1883, 1885, 1791, 1894, 1886, 1898, 1895, 1887, 1899, 1901,
     1946, 1943, 1902, 1947, 1949, 1903, 1908, 1950, 1907, 1909, 1951, 1913,
     1910, 2654, 1914, 1911, 2655, 1915, 1917, 1972, 1995, 1918, 1973, 2717,
     1919, 1974, 2718, 1978]
  , [     1975, 2016, 1979, 1981, 2017, 2009, 1982, 2018, 2010, 1983, 2019, 2011,
     2013, 2025, 2022, 2014, 2026, 2023, 2015, 2027, 2029, 2747, 2749, 2030,
     2777, 2750, 2031, 2036, 2751, 2035, 2037, 2781, 2041, 2038, 2782, 2042,
     2039, 2783, 2043, 2045, 2890, 2863, 2046, 2891, 2867, 2047, 2804, 2873,
     2803, 2805, 2874, 2809, 2806, 2875, 2810, 2807, 2905, 2811, 2813, 2906,
     2879, 2814, 2907, 2909]
  , [     2815, 2918, 2910, 2922, 2919, 2911, 2923, 2925, 2970, 2967, 2926, 2971,
     2973, 2927, 2932, 2974, 2931, 2933, 2975, 2937, 2934, 3325, 2938, 2935,
     3326, 2939, 2941, 2996, 3019, 2942, 2997, 3431, 2943, 2998, 3437, 3002,
     2999, 3040, 3003, 3005, 3041, 3033, 3006, 3042, 3034, 3007, 3043, 3035,
     3037, 3049, 3046, 3038, 3050, 3047, 3039, 3051, 3053, 3509]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 506,
    maskSum lsU (getMask i) = i + 267 := by decide

theorem M_ok : ∀ i ∈ Finset.range 506,
    maskSum lsU (getMask i) = i + 267 := by
  intro i hi
  have hi' : i < 506 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 267 ≤ n → n ≤ 772 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 267), ?_⟩
  have h := M_ok (n - 267) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 267 ≤ n → n + 267 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 267 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 267 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (267 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36719
