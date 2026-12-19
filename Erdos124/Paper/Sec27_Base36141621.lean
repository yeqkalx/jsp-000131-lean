import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 14, 16, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 14, 16, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `449` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·210 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36141621

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 14, 16, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 210

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (14, 1), (16, 1),
   (21, 1), (3, 3), (6, 2), (3, 4), (14, 2),
   (6, 3), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (14, 1), (16, 1),
   (21, 1), (3, 3), (6, 2), (3, 4), (14, 2),
   (6, 3), (3, 5), (16, 2), (21, 2), (3, 6),
   (6, 4), (3, 7), (14, 3), (16, 3), (3, 8),
   (6, 5), (21, 3), (3, 9), (14, 4), (6, 6),
   (3, 10), (16, 4), (3, 11), (21, 4), (6, 7),
   (3, 12), (14, 5), (16, 5), (3, 13), (6, 8),
   (21, 5), (3, 14), (14, 6), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 658 + 210 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     510, 518, 528, 511, 519, 529, 522, 544, 530, 523, 545, 531,
     525, 546, 533, 526, 536, 534, 527, 537, 535, 552, 538, 560,
     553, 539, 561, 554, 541, 562, 555, 542, 563, 557, 543, 565,
     558, 568, 566, 559, 569, 567, 590, 570, 598, 591, 571, 599,
     616, 573, 624, 617, 574, 625, 618, 575, 626, 619, 606, 627,
     621, 607, 629, 622]
  , [     632, 630, 623, 633, 631, 685, 634, 693, 686, 635, 694, 687,
     637, 695, 718, 638, 726, 719, 639, 727, 744, 701, 752, 745,
     702, 753, 746, 703, 754, 747, 734, 755, 749, 735, 757, 750,
     760, 758, 751, 761, 759, 809, 762, 817, 810, 763, 818, 811,
     765, 819, 813, 766, 821, 814, 767, 822, 815, 825, 823, 846,
     826, 854, 847, 827]
  , [     855, 872, 829, 880, 873, 830, 881, 874, 831, 882, 875, 862,
     883, 877, 863, 885, 878, 888, 886, 879, 889, 887, 941, 890,
     949, 942, 891, 950, 943, 893, 951, 974, 894, 982, 975, 895,
     983, 1000, 957, 1008, 1001, 958, 1009, 1002, 959, 1010, 1003, 990,
     1011, 1005, 991, 1013, 1006, 1016, 1014, 1007, 1017, 1015, 1469, 1018,
     1513, 1470, 1019, 1514]
  , [     1471, 1021, 1515, 1502, 1022, 1517, 1503, 1023, 1518, 1528, 1526, 1519,
     1529, 1527, 2510, 1530, 1538, 2511, 1531, 1539, 2536, 1533, 1541, 2537,
     1534, 1542, 1552, 1535, 1543, 1553, 1546, 1568, 1554, 1547, 1569, 1555,
     1549, 1570, 1557, 1550, 1560, 1558, 1551, 1561, 1559, 1576, 1562, 1584,
     1577, 1563, 1585, 1578, 1565, 1586, 1579, 1566, 1587, 1581, 1567, 1589,
     1582, 1592, 1590, 1583]
  , [     1593, 1591, 1614, 1594, 1622, 1615, 1595, 1623, 1640, 1597, 1648, 1641,
     1598, 1649, 1642, 1599, 1650, 1643, 1630, 1651, 1645, 1631, 1653, 1646,
     1656, 1654, 1647, 1657, 1655, 1709, 1658, 1717, 1710, 1659, 1718, 1711,
     1661, 1719, 1742, 1662, 1750, 1743, 1663, 1751, 1768, 1725, 1776, 1769,
     1726, 1777, 1770, 1727, 1778, 1771, 1758, 1779, 1773, 1759, 1781, 1774,
     1784, 1782, 1775, 1785]
  , [     1783, 1833, 1786, 1841, 1834, 1787, 1842, 1835, 1789, 1843, 1837, 1790,
     1845, 1838, 1791, 1846, 1839, 1849, 1847, 1870, 1850, 1878, 1871, 1851,
     1879, 1896, 1853, 1904, 1897, 1854, 1905, 1898, 1855, 1906, 1899, 1886,
     1907, 1901, 1887, 1909, 1902, 1912, 1910, 1903, 1913, 1911, 1965, 1914,
     1973, 1966, 1915, 1974, 1967, 1917, 1975, 1998, 1918, 2006, 1999, 1919,
     2007, 2024, 1981, 2032]
  , [     2025, 1982, 2033, 2026, 1983, 2034, 2027, 2014, 2035, 2029, 2015, 2037,
     2030, 2040, 2038, 2031, 2041, 2039, 3022, 2042, 3030, 3023, 2043, 3031,
     3048, 2045, 3056, 3049, 2046, 3057, 3050, 2047, 3058, 3051, 3038, 3059,
     3053, 3039, 3061, 3054, 3064, 3062, 3055, 3065, 3063, 3517, 3066, 3561,
     3518, 3067, 3562, 3519, 3069, 3563, 3550, 3070, 3565, 3551, 3071, 3566,
     3576, 3574, 3567, 3577]
  , [     3575]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 449,
    maskSum lsU (getMask i) = i + 210 := by decide

theorem M_ok : ∀ i ∈ Finset.range 449,
    maskSum lsU (getMask i) = i + 210 := by
  intro i hi
  have hi' : i < 449 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 210 ≤ n → n ≤ 658 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 210), ?_⟩
  have h := M_ok (n - 210) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 210 ≤ n → n + 210 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 210 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 210 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (210 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36141621
