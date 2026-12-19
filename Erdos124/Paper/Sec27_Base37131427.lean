import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 13, 14, 27}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 13, 14, 27}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `389` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·225 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37131427

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 13, 14, 27}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 225

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (13, 1), (14, 1),
   (3, 3), (27, 1), (7, 2), (3, 4), (13, 2),
   (14, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (13, 1), (14, 1),
   (3, 3), (27, 1), (7, 2), (3, 4), (13, 2),
   (14, 2), (3, 5), (7, 3), (3, 6), (27, 2),
   (3, 7), (13, 3), (7, 4), (14, 3), (3, 8),
   (7, 5), (3, 9), (27, 3), (13, 4), (14, 4),
   (3, 10), (7, 6), (3, 11), (13, 5), (3, 12),
   (27, 4), (14, 5), (7, 7), (3, 13), (3, 14),
   (13, 6), (7, 8), (14, 6), (3, 15), (27, 5)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 613 + 225 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     558, 566, 510, 559, 567, 511, 648, 572, 571, 646, 573, 616,
     624, 650, 574, 625, 651, 575, 618, 626, 620, 619, 627, 621,
     629, 632, 663, 622, 630, 668, 623, 631, 634, 680, 636, 635,
     670, 637, 776, 671, 682, 638, 684, 683, 639, 685, 693, 696,
     779, 686, 694, 789, 687, 695, 698, 790, 700, 699, 791, 701,
     744, 752, 795, 702]
  , [     753, 808, 703, 746, 754, 748, 747, 755, 749, 757, 760, 811,
     750, 758, 821, 751, 759, 762, 822, 764, 763, 823, 765, 904,
     828, 827, 766, 829, 872, 767, 906, 830, 881, 907, 831, 874,
     882, 876, 875, 883, 877, 885, 888, 919, 878, 886, 924, 879,
     887, 890, 936, 892, 891, 926, 893, 1384, 927, 938, 894, 940,
     939, 895, 941, 949]
  , [     952, 1387, 942, 950, 1397, 943, 951, 954, 1398, 956, 955, 1399,
     957, 1000, 1008, 1403, 958, 1009, 2285, 959, 1002, 1010, 1004, 1003,
     1011, 1005, 1013, 1016, 1542, 1006, 1014, 1543, 1007, 1015, 1018, 1547,
     1020, 1019, 1557, 1021, 1512, 1520, 1558, 1022, 1521, 1559, 1023, 1514,
     1522, 1516, 1515, 1523, 1517, 1525, 1528, 1566, 1518, 1526, 1567, 1519,
     1527, 1530, 1579, 1532]
  , [     1531, 1589, 1533, 2474, 1582, 1590, 1534, 1583, 1591, 1535, 1672, 1596,
     1595, 1670, 1597, 1640, 1648, 1674, 1598, 1649, 1675, 1599, 1642, 1650,
     1644, 1643, 1651, 1645, 1653, 1656, 1687, 1646, 1654, 1692, 1647, 1655,
     1658, 1704, 1660, 1659, 1694, 1661, 1800, 1695, 1706, 1662, 1708, 1707,
     1663, 1709, 1717, 1720, 1803, 1710, 1718, 1813, 1711, 1719, 1722, 1814,
     1724, 1723, 1815, 1725]
  , [     1768, 1776, 1819, 1726, 1777, 1832, 1727, 1770, 1778, 1772, 1771, 1779,
     1773, 1781, 1784, 1835, 1774, 1782, 1845, 1775, 1783, 1786, 1846, 1788,
     1787, 1847, 1789, 1928, 1852, 1851, 1790, 1853, 1896, 1791, 1930, 1854,
     1905, 1931, 1855, 1898, 1906, 1900, 1899, 1907, 1901, 1909, 1912, 1943,
     1902, 1910, 1948, 1903, 1911, 1914, 1960, 1916, 1915, 1950, 1917, 2797,
     1951, 1962, 1918, 1964]
  , [     1963, 1919, 1965, 1973, 1976, 2870, 1966, 1974, 2871, 1967, 1975, 1978,
     2875, 1980, 1979, 2920, 1981, 2024, 2032, 2929, 1982, 2033, 2922, 1983,
     2026, 2034, 2028, 2027, 2035, 2029, 2037, 2040, 2934, 2030, 2038, 2935,
     2031, 2039, 2042, 2939, 2044, 2043, 3432, 2045, 2986, 2942, 2988, 2046,
     2943, 2989, 2047, 3000, 3435, 2990, 2998, 3445, 2991, 2999, 3002, 3446,
     3004, 3003, 3447, 3005]
  , [     3048, 3056, 3451, 3006, 3057]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 389,
    maskSum lsU (getMask i) = i + 225 := by decide

theorem M_ok : ∀ i ∈ Finset.range 389,
    maskSum lsU (getMask i) = i + 225 := by
  intro i hi
  have hi' : i < 389 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 225 ≤ n → n ≤ 613 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 225), ?_⟩
  have h := M_ok (n - 225) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 225 ≤ n → n + 225 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 225 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 225 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (225 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37131427
