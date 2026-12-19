import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 15, 17, 25}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 15, 17, 25}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `493` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·249 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37151725

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 15, 17, 25}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 249

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (15, 1), (17, 1),
   (25, 1), (3, 3), (7, 2), (3, 4), (15, 2),
   (3, 5), (17, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (15, 1), (17, 1),
   (25, 1), (3, 3), (7, 2), (3, 4), (15, 2),
   (3, 5), (17, 2), (7, 3), (25, 2), (3, 6),
   (3, 7), (7, 4), (15, 3), (17, 3), (3, 8),
   (25, 3), (7, 5), (3, 9), (15, 4), (3, 10),
   (17, 4), (7, 6), (3, 11), (25, 4), (3, 12),
   (15, 5), (7, 7), (17, 5), (3, 13), (3, 14),
   (7, 8), (25, 5), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 741 + 249 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     524, 523, 532, 525, 545, 533, 577, 526, 536, 534, 527, 537,
     535, 549, 1041, 538, 552, 540, 539, 553, 541, 561, 583, 554,
     542, 556, 555, 543, 557, 596, 565, 609, 558, 568, 566, 559,
     569, 567, 601, 599, 570, 646, 572, 571, 604, 573, 617, 605,
     625, 574, 618, 606, 575, 619, 607, 621, 654, 629, 662, 622,
     632, 630, 623, 633]
  , [     631, 680, 668, 634, 681, 636, 635, 711, 637, 670, 684, 683,
     638, 685, 724, 639, 737, 686, 696, 694, 687, 697, 695, 729,
     727, 698, 790, 700, 699, 732, 701, 745, 733, 753, 702, 746,
     734, 703, 747, 735, 749, 798, 757, 811, 750, 760, 758, 751,
     761, 759, 824, 822, 762, 825, 764, 763, 855, 765, 902, 828,
     827, 766, 829, 873]
  , [     767, 881, 830, 874, 862, 831, 875, 863, 877, 910, 885, 918,
     878, 888, 886, 879, 889, 887, 936, 924, 890, 937, 892, 891,
     967, 893, 926, 940, 939, 894, 941, 980, 895, 993, 942, 952,
     950, 943, 953, 951, 985, 983, 954, 1405, 956, 955, 988, 957,
     1001, 989, 1009, 958, 1002, 990, 959, 1003, 991, 1005, 1497, 1013,
     1466, 1006, 1016, 1014]
  , [     1007, 1017, 1015, 1501, 1521, 1018, 1514, 1020, 1019, 1515, 1021, 1517,
     2414, 1525, 1022, 1518, 1528, 1023, 1519, 1529, 1527, 2473, 2428, 1530,
     2503, 1532, 1531, 1536, 1533, 2430, 1537, 2516, 1534, 2529, 1538, 1535,
     1540, 1539, 2489, 1541, 2521, 2519, 1544, 1542, 1552, 1545, 1543, 1553,
     2537, 1546, 2545, 1548, 1547, 1556, 1549, 1569, 1557, 1601, 1550, 1560,
     1558, 1551, 1561, 1559]
  , [     1573, 2553, 1562, 1576, 1564, 1563, 1577, 1565, 1585, 1607, 1578, 1566,
     1580, 1579, 1567, 1581, 1620, 1589, 1633, 1582, 1592, 1590, 1583, 1593,
     1591, 1625, 1623, 1594, 1670, 1596, 1595, 1628, 1597, 1641, 1629, 1649,
     1598, 1642, 1630, 1599, 1643, 1631, 1645, 1678, 1653, 1686, 1646, 1656,
     1654, 1647, 1657, 1655, 1704, 1692, 1658, 1705, 1660, 1659, 1735, 1661,
     1694, 1708, 1707, 1662]
  , [     1709, 1748, 1663, 1761, 1710, 1720, 1718, 1711, 1721, 1719, 1753, 1751,
     1722, 1814, 1724, 1723, 1756, 1725, 1769, 1757, 1777, 1726, 1770, 1758,
     1727, 1771, 1759, 1773, 1822, 1781, 1835, 1774, 1784, 1782, 1775, 1785,
     1783, 1848, 1846, 1786, 1849, 1788, 1787, 1879, 1789, 1926, 1852, 1851,
     1790, 1853, 1897, 1791, 1905, 1854, 1898, 1886, 1855, 1899, 1887, 1901,
     1934, 1909, 1942, 1902]
  , [     1912, 1910, 1903, 1913, 1911, 1960, 1948, 1914, 1961, 1916, 1915, 1991,
     1917, 1950, 1964, 1963, 1918, 1965, 2004, 1919, 2017, 1966, 1976, 1974,
     1967, 1977, 1975, 2009, 2007, 1978, 2814, 1980, 1979, 2012, 1981, 2025,
     2013, 2033, 1982, 2026, 2014, 1983, 2027, 2015, 2029, 2926, 2037, 2934,
     2030, 2040, 2038, 2031, 2041, 2039, 2985, 2940, 2042, 3015, 2044, 2043,
     2988, 2045, 2942, 2989]
  , [     3028, 2046, 3041, 2990, 2047, 2998, 2991, 3001, 2999, 3033, 3031, 3002,
     3453, 3004, 3003, 3036, 3005, 3049, 3037, 3057, 3006, 3050, 3038, 3007,
     3051, 3039, 3053, 3545, 3061, 3514, 3054, 3064, 3062, 3055, 3065, 3063,
     3549, 3569, 3066, 3562, 3068, 3067, 3563, 3069, 3565]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 493,
    maskSum lsU (getMask i) = i + 249 := by decide

theorem M_ok : ∀ i ∈ Finset.range 493,
    maskSum lsU (getMask i) = i + 249 := by
  intro i hi
  have hi' : i < 493 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 249 ≤ n → n ≤ 741 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 249), ?_⟩
  have h := M_ok (n - 249) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 249 ≤ n → n + 249 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 249 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 249 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (249 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37151725
