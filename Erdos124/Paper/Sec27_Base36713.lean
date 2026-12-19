import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 7, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 7, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `438` entries for the `12` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·211 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36713

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 7, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 211

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (7, 1), (3, 2), (13, 1),
   (3, 3), (6, 2), (7, 2), (3, 4), (13, 2),
   (6, 3), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (7, 1), (3, 2), (13, 1),
   (3, 3), (6, 2), (7, 2), (3, 4), (13, 2),
   (6, 3), (3, 5), (7, 3), (3, 6), (6, 4),
   (3, 7), (13, 3), (7, 4), (3, 8), (6, 5),
   (7, 5), (3, 9), (13, 4), (6, 6), (3, 10),
   (7, 6), (3, 11), (6, 7), (13, 5), (3, 12),
   (7, 7), (3, 13), (6, 8), (3, 14), (13, 6),
   (7, 8), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 648 + 211 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     491, 493, 500, 555, 494, 501, 585, 495, 502, 586, 506, 503,
     587, 507, 509, 1029, 571, 510, 1030, 591, 511, 608, 602, 575,
     609, 603, 605, 610, 612, 606, 611, 613, 607, 617, 614, 666,
     618, 615, 667, 619, 621, 628, 670, 622, 629, 671, 623, 630,
     771, 634, 631, 777, 635, 637, 692, 713, 638, 693, 714, 639,
     694, 715, 698, 695]
  , [     783, 699, 701, 794, 719, 702, 736, 730, 703, 737, 731, 733,
     738, 740, 734, 739, 741, 735, 745, 742, 811, 746, 743, 841,
     747, 749, 756, 815, 750, 757, 826, 751, 758, 827, 762, 759,
     847, 763, 765, 858, 831, 766, 859, 861, 767, 868, 862, 867,
     869, 863, 873, 870, 922, 874, 871, 923, 875, 877, 884, 926,
     878, 885, 927, 879]
  , [     886, 1257, 890, 887, 1258, 891, 893, 948, 969, 894, 949, 970,
     895, 950, 971, 954, 951, 1274, 955, 957, 1275, 975, 958, 992,
     986, 959, 993, 987, 989, 994, 996, 990, 995, 997, 991, 1001,
     998, 1383, 1002, 999, 1389, 1003, 1005, 1012, 1397, 1006, 1013, 1398,
     1007, 1014, 1399, 1018, 1015, 1405, 1019, 1021, 1406, 1461, 1022, 1407,
     1462, 1023, 1466, 1463]
  , [     1547, 1467, 1469, 2413, 1487, 1470, 1504, 1498, 1471, 1505, 1499, 1501,
     1506, 1508, 1502, 1507, 1509, 1503, 1513, 1510, 1567, 1514, 1511, 2486,
     1515, 1517, 1524, 1579, 1518, 1525, 1609, 1519, 1526, 1610, 1530, 1527,
     1611, 1531, 1533, 2530, 1595, 1534, 2531, 1615, 1535, 1632, 1626, 1599,
     1633, 1627, 1629, 1634, 1636, 1630, 1635, 1637, 1631, 1641, 1638, 1690,
     1642, 1639, 1691, 1643]
  , [     1645, 1652, 1694, 1646, 1653, 1695, 1647, 1654, 1795, 1658, 1655, 1801,
     1659, 1661, 1716, 1737, 1662, 1717, 1738, 1663, 1718, 1739, 1722, 1719,
     1807, 1723, 1725, 1818, 1743, 1726, 1760, 1754, 1727, 1761, 1755, 1757,
     1762, 1764, 1758, 1763, 1765, 1759, 1769, 1766, 1835, 1770, 1767, 1865,
     1771, 1773, 1780, 1839, 1774, 1781, 1850, 1775, 1782, 1851, 1786, 1783,
     1871, 1787, 1789, 1882]
  , [     1855, 1790, 1883, 1885, 1791, 1892, 1886, 1891, 1893, 1887, 1897, 1894,
     1946, 1898, 1895, 1947, 1899, 1901, 1908, 1950, 1902, 1909, 1951, 1903,
     1910, 2813, 1914, 1911, 2814, 1915, 1917, 1972, 1993, 1918, 1973, 1994,
     1919, 1974, 1995, 1978, 1975, 2919, 1979, 1981, 2925, 1999, 1982, 2016,
     2010, 1983, 2017, 2011, 2013, 2018, 2020, 2014, 2019, 2021, 2015, 2025,
     2022, 2997, 2026, 2023]
  , [     2998, 2027, 2029, 2036, 3322, 2030, 2037, 3323, 2031, 2038, 3040, 2042,
     2039, 3041, 2043, 2045, 3042, 3044, 2046, 3043, 3045, 2047, 3049, 3046,
     3431, 3050, 3047, 3437, 3051, 3053, 3060, 3445, 3054, 3061, 3446, 3055,
     3062, 3447, 3066, 3063, 3453, 3067, 3069, 3454, 3509, 3070, 3455, 3510,
     3071, 3514, 3511, 3595, 3515, 3517]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 438,
    maskSum lsU (getMask i) = i + 211 := by decide

theorem M_ok : ∀ i ∈ Finset.range 438,
    maskSum lsU (getMask i) = i + 211 := by
  intro i hi
  have hi' : i < 438 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 211 ≤ n → n ≤ 648 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 211), ?_⟩
  have h := M_ok (n - 211) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 211 ≤ n → n + 211 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 211 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 211 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (211 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36713
