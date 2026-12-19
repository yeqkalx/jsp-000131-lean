import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 17, 18, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 17, 18, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `499` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·233 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36171819

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 17, 18, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 233

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (17, 1), (18, 1),
   (19, 1), (3, 3), (6, 2), (3, 4), (6, 3),
   (3, 5), (17, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (17, 1), (18, 1),
   (19, 1), (3, 3), (6, 2), (3, 4), (6, 3),
   (3, 5), (17, 2), (18, 2), (19, 2), (3, 6),
   (6, 4), (3, 7), (17, 3), (18, 3), (3, 8),
   (19, 3), (6, 5), (3, 9), (6, 6), (3, 10),
   (17, 4), (18, 4), (19, 4), (3, 11), (6, 7),
   (3, 12), (17, 5), (3, 13), (6, 8), (18, 5),
   (19, 5), (3, 14), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 731 + 233 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     520, 519, 544, 521, 529, 545, 522, 530, 546, 523, 531, 547,
     525, 533, 549, 526, 534, 550, 527, 535, 551, 537, 553, 561,
     538, 554, 562, 539, 555, 563, 541, 557, 565, 542, 558, 566,
     543, 559, 567, 589, 569, 613, 590, 570, 614, 591, 571, 615,
     601, 573, 625, 602, 574, 626, 603, 575, 627, 605, 621, 629,
     606, 622, 630, 607]
  , [     623, 631, 669, 633, 693, 670, 634, 694, 671, 635, 695, 717,
     637, 741, 718, 638, 742, 719, 639, 743, 729, 701, 753, 730,
     702, 754, 731, 703, 755, 733, 749, 757, 734, 750, 758, 735,
     751, 759, 793, 761, 817, 794, 762, 818, 795, 763, 819, 797,
     765, 821, 798, 766, 822, 799, 767, 823, 845, 825, 869, 846,
     826, 870, 847, 827]
  , [     871, 857, 829, 881, 858, 830, 882, 859, 831, 883, 861, 877,
     885, 862, 878, 886, 863, 879, 887, 925, 889, 949, 926, 890,
     950, 927, 891, 951, 973, 893, 997, 974, 894, 998, 975, 895,
     999, 985, 957, 1009, 986, 958, 1010, 987, 959, 1011, 989, 1005,
     1013, 990, 1006, 1014, 991, 1007, 1015, 1485, 1017, 1509, 1486, 1018,
     1510, 1487, 1019, 1511]
  , [     1497, 1021, 1521, 1498, 1022, 1522, 1499, 1023, 1523, 1501, 1517, 1525,
     1502, 1518, 1526, 1503, 1519, 1527, 2419, 1529, 2413, 2421, 1530, 2414,
     2422, 1531, 2415, 2423, 1533, 2425, 2485, 1534, 2426, 2486, 1535, 2427,
     2487, 1537, 2429, 2533, 1538, 2430, 2534, 1539, 2431, 2535, 1541, 2493,
     2545, 1542, 2494, 1544, 1543, 1568, 1545, 1553, 1569, 1546, 1554, 1570,
     1547, 1555, 1571, 1549]
  , [     1557, 1573, 1550, 1558, 1574, 1551, 1559, 1575, 1561, 1577, 1585, 1562,
     1578, 1586, 1563, 1579, 1587, 1565, 1581, 1589, 1566, 1582, 1590, 1567,
     1583, 1591, 1613, 1593, 1637, 1614, 1594, 1638, 1615, 1595, 1639, 1625,
     1597, 1649, 1626, 1598, 1650, 1627, 1599, 1651, 1629, 1645, 1653, 1630,
     1646, 1654, 1631, 1647, 1655, 1693, 1657, 1717, 1694, 1658, 1718, 1695,
     1659, 1719, 1741, 1661]
  , [     1765, 1742, 1662, 1766, 1743, 1663, 1767, 1753, 1725, 1777, 1754, 1726,
     1778, 1755, 1727, 1779, 1757, 1773, 1781, 1758, 1774, 1782, 1759, 1775,
     1783, 1817, 1785, 1841, 1818, 1786, 1842, 1819, 1787, 1843, 1821, 1789,
     1845, 1822, 1790, 1846, 1823, 1791, 1847, 1869, 1849, 1893, 1870, 1850,
     1894, 1871, 1851, 1895, 1881, 1853, 1905, 1882, 1854, 1906, 1883, 1855,
     1907, 1885, 1901, 1909]
  , [     1886, 1902, 1910, 1887, 1903, 1911, 1949, 1913, 1973, 1950, 1914, 1974,
     1951, 1915, 1975, 1997, 1917, 2021, 1998, 1918, 2022, 1999, 1919, 2023,
     2009, 1981, 2033, 2010, 1982, 2034, 2011, 1983, 2035, 2013, 2029, 2037,
     2014, 2030, 2038, 2015, 2031, 2039, 2931, 2041, 2925, 2933, 2042, 2926,
     2934, 2043, 2927, 2935, 2045, 2937, 2997, 2046, 2938, 2998, 2047, 2939,
     2999, 3021, 2941, 3045]
  , [     3022, 2942, 3046, 3023, 2943, 3047, 3033, 3005, 3057, 3034, 3006, 3058,
     3035, 3007, 3059, 3037, 3053, 3061, 3038, 3054, 3062, 3039, 3055, 3063,
     3533, 3065, 3557, 3534, 3066, 3558, 3535, 3067, 3559, 3545, 3069, 3569,
     3546, 3070, 3570, 3547, 3071, 3571, 3549, 3565, 3573, 3550, 3566, 3574,
     3551, 3567, 3575]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 499,
    maskSum lsU (getMask i) = i + 233 := by decide

theorem M_ok : ∀ i ∈ Finset.range 499,
    maskSum lsU (getMask i) = i + 233 := by
  intro i hi
  have hi' : i < 499 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 233 ≤ n → n ≤ 731 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 233), ?_⟩
  have h := M_ok (n - 233) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 233 ≤ n → n + 233 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 233 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 233 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (233 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36171819
