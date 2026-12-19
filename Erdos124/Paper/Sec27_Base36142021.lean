import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 14, 20, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 14, 20, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `417` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·228 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36142021

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 14, 20, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 228

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (14, 1), (20, 1),
   (21, 1), (3, 3), (6, 2), (3, 4), (14, 2),
   (6, 3), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (14, 1), (20, 1),
   (21, 1), (3, 3), (6, 2), (3, 4), (14, 2),
   (6, 3), (3, 5), (20, 2), (21, 2), (3, 6),
   (6, 4), (3, 7), (14, 3), (3, 8), (6, 5),
   (20, 3), (21, 3), (3, 9), (14, 4), (6, 6),
   (3, 10), (20, 4), (3, 11), (21, 4), (6, 7),
   (3, 12), (14, 5), (3, 13), (6, 8), (20, 5),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 644 + 228 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     527, 549, 536, 534, 550, 537, 535, 551, 538, 554, 582, 539,
     555, 583, 541, 557, 608, 542, 558, 609, 543, 559, 610, 568,
     566, 611, 569, 567, 613, 570, 598, 614, 571, 599, 615, 573,
     618, 677, 574, 619, 678, 575, 621, 679, 606, 622, 710, 607,
     623, 711, 632, 630, 736, 633, 631, 737, 634, 687, 738, 635,
     694, 739, 637, 695]
  , [     741, 638, 726, 742, 639, 727, 743, 701, 746, 801, 702, 747,
     802, 703, 749, 803, 734, 750, 805, 735, 751, 806, 760, 758,
     807, 761, 759, 838, 762, 811, 839, 763, 813, 864, 765, 814,
     865, 766, 815, 866, 767, 822, 867, 825, 823, 869, 826, 854,
     870, 827, 855, 871, 829, 874, 933, 830, 875, 934, 831, 877,
     935, 862, 878, 966]
  , [     863, 879, 967, 888, 886, 992, 889, 887, 993, 890, 943, 994,
     891, 950, 995, 893, 951, 997, 894, 982, 998, 895, 983, 999,
     957, 1002, 1401, 958, 1003, 1402, 959, 1005, 1403, 990, 1006, 1405,
     991, 1007, 1406, 1016, 1014, 1407, 1017, 1015, 1469, 1018, 2502, 1470,
     1019, 2503, 1471, 1021, 2528, 1502, 1022, 2529, 1503, 1023, 2530, 1528,
     1526, 2531, 1529, 1527]
  , [     2533, 1530, 2518, 2534, 1531, 2519, 1544, 1533, 2538, 1545, 1534, 2539,
     1546, 1535, 2541, 1547, 1569, 2542, 1549, 1570, 2543, 1550, 1571, 2550,
     1551, 1573, 1560, 1558, 1574, 1561, 1559, 1575, 1562, 1578, 1606, 1563,
     1579, 1607, 1565, 1581, 1632, 1566, 1582, 1633, 1567, 1583, 1634, 1592,
     1590, 1635, 1593, 1591, 1637, 1594, 1622, 1638, 1595, 1623, 1639, 1597,
     1642, 1701, 1598, 1643]
  , [     1702, 1599, 1645, 1703, 1630, 1646, 1734, 1631, 1647, 1735, 1656, 1654,
     1760, 1657, 1655, 1761, 1658, 1711, 1762, 1659, 1718, 1763, 1661, 1719,
     1765, 1662, 1750, 1766, 1663, 1751, 1767, 1725, 1770, 1825, 1726, 1771,
     1826, 1727, 1773, 1827, 1758, 1774, 1829, 1759, 1775, 1830, 1784, 1782,
     1831, 1785, 1783, 1862, 1786, 1835, 1863, 1787, 1837, 1888, 1789, 1838,
     1889, 1790, 1839, 1890]
  , [     1791, 1846, 1891, 1849, 1847, 1893, 1850, 1878, 1894, 1851, 1879, 1895,
     1853, 1898, 1957, 1854, 1899, 1958, 1855, 1901, 1959, 1886, 1902, 1990,
     1887, 1903, 1991, 1912, 1910, 2016, 1913, 1911, 2017, 1914, 1967, 2018,
     1915, 1974, 2019, 1917, 1975, 2021, 1918, 2006, 2022, 1919, 2007, 2023,
     1981, 2026, 3014, 1982, 2027, 3015, 1983, 2029, 3040, 2014, 2030, 3041,
     2015, 2031, 3042, 2040]
  , [     2038, 3043, 2041, 2039, 3045, 2042, 3030, 3046, 2043, 3031, 3047, 2045,
     3050, 3449, 2046, 3051, 3450, 2047, 3053, 3451, 3038, 3054, 3453, 3039,
     3055, 3454, 3064, 3062, 3455, 3065, 3063, 3517, 3066]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 417,
    maskSum lsU (getMask i) = i + 228 := by decide

theorem M_ok : ∀ i ∈ Finset.range 417,
    maskSum lsU (getMask i) = i + 228 := by
  intro i hi
  have hi' : i < 417 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 228 ≤ n → n ≤ 644 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 228), ?_⟩
  have h := M_ok (n - 228) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 228 ≤ n → n + 228 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 228 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 228 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (228 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36142021
