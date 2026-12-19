import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 7, 18, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 7, 18, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `524` entries for the `12` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·247 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4671821

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 7, 18, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 247

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (7, 1), (4, 2), (18, 1),
   (21, 1), (6, 2), (7, 2), (4, 3), (6, 3),
   (4, 4), (18, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (7, 1), (4, 2), (18, 1),
   (21, 1), (6, 2), (7, 2), (4, 3), (6, 3),
   (4, 4), (18, 2), (7, 3), (21, 2), (4, 5),
   (6, 4), (7, 4), (4, 6), (18, 3), (6, 5),
   (21, 3), (4, 7), (7, 5), (6, 6), (4, 8),
   (18, 4), (7, 6), (21, 4), (4, 9), (6, 7),
   (7, 7), (4, 10), (6, 8), (18, 5), (21, 5),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 770 + 247 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     534, 549, 527, 536, 535, 576, 552, 537, 560, 538, 540, 578,
     554, 539, 541, 564, 542, 557, 563, 558, 543, 566, 583, 559,
     568, 567, 608, 586, 569, 594, 570, 572, 589, 595, 571, 573,
     598, 574, 591, 600, 599, 575, 616, 601, 624, 602, 604, 654,
     618, 603, 605, 628, 606, 621, 627, 622, 607, 630, 666, 623,
     632, 631, 667, 669]
  , [     633, 670, 634, 636, 686, 671, 635, 637, 687, 638, 695, 736,
     714, 639, 722, 698, 700, 717, 723, 699, 701, 726, 702, 719,
     728, 727, 703, 744, 729, 752, 730, 732, 845, 746, 731, 733,
     756, 734, 749, 755, 750, 735, 758, 857, 751, 760, 759, 910,
     874, 761, 861, 762, 764, 877, 883, 763, 765, 886, 766, 879,
     888, 887, 767, 925]
  , [     889, 926, 890, 892, 942, 927, 891, 893, 943, 894, 951, 992,
     970, 895, 978, 954, 956, 973, 979, 955, 957, 982, 958, 975,
     984, 983, 959, 1000, 985, 1008, 986, 988, 1277, 1002, 987, 989,
     1012, 990, 1005, 1011, 1006, 991, 1014, 1404, 1007, 1016, 1015, 1405,
     1455, 1017, 1463, 1018, 1020, 1407, 1490, 1019, 1021, 1485, 1022, 1467,
     1469, 1494, 1023, 1487]
  , [     1496, 1495, 1471, 1512, 1497, 1520, 1498, 1500, 2265, 1514, 1499, 1501,
     1524, 1502, 1517, 1523, 1518, 1503, 1526, 2291, 1519, 1528, 1527, 2393,
     2287, 1529, 2295, 1530, 1532, 2297, 2397, 1531, 1533, 1536, 1534, 2299,
     2301, 1537, 1535, 1538, 1540, 2423, 2303, 1539, 1541, 2462, 1542, 2428,
     2478, 1544, 1543, 1552, 2479, 1545, 1568, 1546, 1548, 1554, 1556, 1547,
     1549, 1555, 1550, 2491]
  , [     1558, 1573, 1551, 1560, 1559, 1600, 1576, 1561, 1584, 1562, 1564, 1602,
     1578, 1563, 1565, 1588, 1566, 1581, 1587, 1582, 1567, 1590, 1607, 1583,
     1592, 1591, 1632, 1610, 1593, 1618, 1594, 1596, 1613, 1619, 1595, 1597,
     1622, 1598, 1615, 1624, 1623, 1599, 1640, 1625, 1648, 1626, 1628, 1678,
     1642, 1627, 1629, 1652, 1630, 1645, 1651, 1646, 1631, 1654, 1690, 1647,
     1656, 1655, 1691, 1693]
  , [     1657, 1694, 1658, 1660, 1710, 1695, 1659, 1661, 1711, 1662, 1719, 1760,
     1738, 1663, 1746, 1722, 1724, 1741, 1747, 1723, 1725, 1750, 1726, 1743,
     1752, 1751, 1727, 1768, 1753, 1776, 1754, 1756, 1869, 1770, 1755, 1757,
     1780, 1758, 1773, 1779, 1774, 1759, 1782, 1881, 1775, 1784, 1783, 1934,
     1898, 1785, 1885, 1786, 1788, 1901, 1907, 1787, 1789, 1910, 1790, 1903,
     1912, 1911, 1791, 1949]
  , [     1913, 1950, 1914, 1916, 1966, 1951, 1915, 1917, 1967, 1918, 1975, 2016,
     1994, 1919, 2002, 1978, 1980, 1997, 2003, 1979, 1981, 2006, 1982, 1999,
     2008, 2007, 1983, 2024, 2009, 2032, 2010, 2012, 2777, 2026, 2011, 2013,
     2036, 2014, 2029, 2035, 2030, 2015, 2038, 2803, 2031, 2040, 2039, 2905,
     2799, 2041, 2807, 2042, 2044, 2809, 2909, 2043, 2045, 2925, 2046, 2811,
     2813, 2934, 2047, 2927]
  , [     2936, 2935, 2815, 2973, 2937, 2974, 2938, 2940, 2990, 2975, 2939, 2941,
     2991, 2942, 2999, 3040, 3018, 2943, 3026, 3002, 3004, 3021, 3027, 3003,
     3005, 3030, 3006, 3023, 3032, 3031, 3007, 3048, 3033, 3056, 3034, 3036,
     3325, 3050, 3035, 3037, 3060, 3038, 3053, 3059, 3054, 3039, 3062, 3452,
     3055, 3064, 3063, 3453, 3503, 3065, 3511, 3066, 3068, 3455, 3538, 3067,
     3069, 3533, 3070, 3515]
  , [     3517, 3542, 3071, 3535, 3544, 3543, 3519, 3560, 3545, 3568, 3546, 3548]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 524,
    maskSum lsU (getMask i) = i + 247 := by decide

theorem M_ok : ∀ i ∈ Finset.range 524,
    maskSum lsU (getMask i) = i + 247 := by
  intro i hi
  have hi' : i < 524 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 247 ≤ n → n ≤ 770 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 247), ?_⟩
  have h := M_ok (n - 247) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 247 ≤ n → n + 247 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 247 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 247 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (247 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4671821
