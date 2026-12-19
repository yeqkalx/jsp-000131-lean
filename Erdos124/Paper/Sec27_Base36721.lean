import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 7, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 7, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `502` entries for the `12` smallest labels of the row; the remaining
`25` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·270 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36721

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 7, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 270

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (7, 1), (3, 2), (21, 1),
   (3, 3), (6, 2), (7, 2), (3, 4), (6, 3),
   (3, 5), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (7, 1), (3, 2), (21, 1),
   (3, 3), (6, 2), (7, 2), (3, 4), (6, 3),
   (3, 5), (7, 3), (21, 2), (3, 6), (6, 4),
   (3, 7), (7, 4), (3, 8), (6, 5), (21, 3),
   (7, 5), (3, 9), (6, 6), (3, 10), (7, 6),
   (3, 11), (21, 4), (6, 7), (3, 12), (7, 7),
   (3, 13), (6, 8), (21, 5), (3, 14), (7, 8),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 771 + 270 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     562, 564, 644, 563, 565, 645, 569, 566, 646, 570, 567, 647,
     571, 573, 653, 601, 574, 654, 602, 575, 655, 603, 605, 660,
     618, 606, 661, 619, 607, 662, 624, 622, 663, 625, 623, 669,
     626, 628, 670, 627, 629, 671, 633, 630, 686, 634, 631, 687,
     635, 637, 692, 785, 638, 693, 786, 639, 694, 787, 698, 695,
     793, 699, 701, 794]
  , [     729, 702, 795, 730, 703, 810, 731, 733, 811, 746, 734, 816,
     747, 735, 817, 752, 750, 818, 753, 751, 819, 754, 756, 825,
     755, 757, 826, 761, 758, 827, 762, 759, 857, 763, 765, 858,
     831, 766, 859, 861, 767, 874, 862, 917, 875, 863, 918, 880,
     878, 919, 881, 879, 925, 882, 884, 926, 883, 885, 927, 889,
     886, 942, 890, 887]
  , [     943, 891, 893, 948, 1386, 894, 949, 1387, 895, 950, 1392, 954,
     951, 1393, 955, 957, 1394, 985, 958, 1395, 986, 959, 1401, 987,
     989, 1402, 1002, 990, 1403, 1003, 991, 2199, 1008, 1006, 2205, 1009,
     1007, 2206, 1010, 1012, 2207, 1011, 1013, 2222, 1017, 1014, 2223, 1018,
     1015, 2228, 1019, 1021, 2229, 1514, 1022, 2230, 1515, 1023, 2231, 1520,
     1518, 1536, 1521, 1519]
  , [     1537, 1522, 1524, 1538, 1523, 1525, 1539, 1529, 1526, 1545, 1530, 1527,
     1546, 1531, 1533, 1547, 1549, 1534, 1552, 1550, 1535, 1553, 1551, 2291,
     1554, 1556, 2297, 1555, 1557, 2298, 1561, 1558, 2299, 1562, 1559, 2367,
     1563, 1565, 2397, 1578, 1566, 2398, 1579, 1567, 2399, 1584, 1582, 2414,
     1585, 1583, 2415, 1586, 1588, 1668, 1587, 1589, 1669, 1593, 1590, 1670,
     1594, 1591, 1671, 1595]
  , [     1597, 1677, 1625, 1598, 1678, 1626, 1599, 1679, 1627, 1629, 1684, 1642,
     1630, 1685, 1643, 1631, 1686, 1648, 1646, 1687, 1649, 1647, 1693, 1650,
     1652, 1694, 1651, 1653, 1695, 1657, 1654, 1710, 1658, 1655, 1711, 1659,
     1661, 1716, 1809, 1662, 1717, 1810, 1663, 1718, 1811, 1722, 1719, 1817,
     1723, 1725, 1818, 1753, 1726, 1819, 1754, 1727, 1834, 1755, 1757, 1835,
     1770, 1758, 1840, 1771]
  , [     1759, 1841, 1776, 1774, 1842, 1777, 1775, 1843, 1778, 1780, 1849, 1779,
     1781, 1850, 1785, 1782, 1851, 1786, 1783, 1881, 1787, 1789, 1882, 1855,
     1790, 1883, 1885, 1791, 1898, 1886, 1941, 1899, 1887, 1942, 1904, 1902,
     1943, 1905, 1903, 1949, 1906, 1908, 1950, 1907, 1909, 1951, 1913, 1910,
     1966, 1914, 1911, 1967, 1915, 1917, 1972, 2711, 1918, 1973, 2717, 1919,
     1974, 2718, 1978, 1975]
  , [     2719, 1979, 1981, 2734, 2009, 1982, 2735, 2010, 1983, 2740, 2011, 2013,
     2741, 2026, 2014, 2742, 2027, 2015, 2743, 2032, 2030, 2749, 2033, 2031,
     2750, 2034, 2036, 2751, 2035, 2037, 2781, 2041, 2038, 2782, 2042, 2039,
     2783, 2043, 2045, 2798, 2866, 2046, 2799, 2867, 2047, 2804, 2873, 2803,
     2805, 2874, 2809, 2806, 2875, 2810, 2807, 2905, 2811, 2813, 2906, 2879,
     2814, 2907, 2909, 2815]
  , [     2922, 2910, 2965, 2923, 2911, 2966, 2928, 2926, 2967, 2929, 2927, 2973,
     2930, 2932, 2974, 2931, 2933, 2975, 2937, 2934, 2990, 2938, 2935, 2991,
     2939, 2941, 2996, 3434, 2942, 2997, 3435, 2943, 2998, 3440, 3002, 2999,
     3441, 3003, 3005, 3442, 3033, 3006, 3443, 3034, 3007, 3449, 3035, 3037,
     3450, 3050, 3038, 3451, 3051, 3039]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 502,
    maskSum lsU (getMask i) = i + 270 := by decide

theorem M_ok : ∀ i ∈ Finset.range 502,
    maskSum lsU (getMask i) = i + 270 := by
  intro i hi
  have hi' : i < 502 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 270 ≤ n → n ≤ 771 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base36721
