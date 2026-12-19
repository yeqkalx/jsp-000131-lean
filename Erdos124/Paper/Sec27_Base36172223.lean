import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 17, 22, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 17, 22, 23}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `491` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·241 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36172223

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 17, 22, 23}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 241

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (17, 1), (22, 1),
   (23, 1), (3, 3), (6, 2), (3, 4), (6, 3),
   (3, 5), (17, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (17, 1), (22, 1),
   (23, 1), (3, 3), (6, 2), (3, 4), (6, 3),
   (3, 5), (17, 2), (22, 2), (23, 2), (3, 6),
   (6, 4), (3, 7), (17, 3), (3, 8), (6, 5),
   (22, 3), (23, 3), (3, 9), (6, 6), (3, 10),
   (17, 4), (3, 11), (22, 4), (23, 4), (6, 7),
   (3, 12), (17, 5), (3, 13), (6, 8), (3, 14),
   (22, 5), (23, 5), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 731 + 241 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     529, 523, 576, 530, 525, 577, 531, 526, 578, 533, 527, 579,
     534, 550, 536, 535, 551, 537, 553, 584, 538, 554, 585, 539,
     555, 586, 541, 557, 587, 542, 558, 589, 543, 559, 590, 566,
     597, 568, 567, 598, 569, 600, 599, 570, 601, 617, 571, 602,
     618, 573, 603, 619, 574, 605, 621, 575, 606, 622, 713, 607,
     623, 714, 630, 685]
  , [     632, 631, 686, 633, 671, 687, 634, 694, 725, 635, 695, 726,
     637, 728, 727, 638, 729, 745, 639, 730, 746, 701, 731, 747,
     702, 733, 749, 703, 734, 750, 806, 735, 751, 807, 758, 809,
     760, 759, 810, 761, 795, 811, 762, 797, 813, 763, 798, 814,
     765, 799, 815, 766, 822, 853, 767, 823, 854, 825, 856, 855,
     826, 857, 873, 827]
  , [     858, 874, 829, 859, 875, 830, 861, 877, 831, 862, 878, 969,
     863, 879, 970, 886, 941, 888, 887, 942, 889, 927, 943, 890,
     950, 981, 891, 951, 982, 893, 984, 983, 894, 985, 1001, 895,
     986, 1002, 957, 987, 1003, 958, 989, 1005, 959, 990, 1006, 1401,
     991, 1007, 1402, 1014, 1493, 1016, 1015, 1494, 1017, 1496, 1495, 1018,
     1497, 1513, 1019, 1498]
  , [     1514, 1021, 1499, 1515, 1022, 1501, 1517, 1023, 1502, 1518, 2410, 1503,
     1519, 2411, 1526, 2397, 1528, 1527, 2398, 1529, 2505, 2399, 1530, 2506,
     2422, 1531, 1536, 2423, 1533, 1537, 2463, 1534, 1538, 2486, 1535, 1539,
     2487, 2518, 1541, 2520, 2519, 1542, 2521, 1544, 1543, 2522, 1545, 2493,
     1552, 1546, 2494, 1553, 1547, 1600, 1554, 1549, 1601, 1555, 1550, 1602,
     1557, 1551, 1603, 1558]
  , [     1574, 1560, 1559, 1575, 1561, 1577, 1608, 1562, 1578, 1609, 1563, 1579,
     1610, 1565, 1581, 1611, 1566, 1582, 1613, 1567, 1583, 1614, 1590, 1621,
     1592, 1591, 1622, 1593, 1624, 1623, 1594, 1625, 1641, 1595, 1626, 1642,
     1597, 1627, 1643, 1598, 1629, 1645, 1599, 1630, 1646, 1737, 1631, 1647,
     1738, 1654, 1709, 1656, 1655, 1710, 1657, 1695, 1711, 1658, 1718, 1749,
     1659, 1719, 1750, 1661]
  , [     1752, 1751, 1662, 1753, 1769, 1663, 1754, 1770, 1725, 1755, 1771, 1726,
     1757, 1773, 1727, 1758, 1774, 1830, 1759, 1775, 1831, 1782, 1833, 1784,
     1783, 1834, 1785, 1819, 1835, 1786, 1821, 1837, 1787, 1822, 1838, 1789,
     1823, 1839, 1790, 1846, 1877, 1791, 1847, 1878, 1849, 1880, 1879, 1850,
     1881, 1897, 1851, 1882, 1898, 1853, 1883, 1899, 1854, 1885, 1901, 1855,
     1886, 1902, 1993, 1887]
  , [     1903, 1994, 1910, 1965, 1912, 1911, 1966, 1913, 1951, 1967, 1914, 1974,
     2005, 1915, 1975, 2006, 1917, 2008, 2007, 1918, 2009, 2025, 1919, 2010,
     2026, 1981, 2011, 2027, 1982, 2013, 2029, 1983, 2014, 2030, 2922, 2015,
     2031, 2923, 2038, 2909, 2040, 2039, 2910, 2041, 3017, 2911, 2042, 3018,
     2934, 2043, 2936, 2935, 2045, 2937, 2975, 2046, 2938, 2998, 2047, 2939,
     2999, 3030, 2941, 3032]
  , [     3031, 2942, 3033, 3049, 2943, 3034, 3050, 3005, 3035, 3051, 3006, 3037,
     3053, 3007, 3038, 3054, 3449, 3039, 3055, 3450, 3062, 3541, 3064, 3063,
     3542, 3065, 3544, 3543, 3066, 3545, 3561, 3067, 3546, 3562, 3069, 3547,
     3563, 3070, 3549, 3565, 3071, 3550, 3566]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 491,
    maskSum lsU (getMask i) = i + 241 := by decide

theorem M_ok : ∀ i ∈ Finset.range 491,
    maskSum lsU (getMask i) = i + 241 := by
  intro i hi
  have hi' : i < 491 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 241 ≤ n → n ≤ 731 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 241), ?_⟩
  have h := M_ok (n - 241) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 241 ≤ n → n + 241 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 241 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 241 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (241 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36172223
