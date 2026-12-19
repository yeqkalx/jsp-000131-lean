import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 13, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 13, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `402` entries for the `12` smallest labels of the row; the remaining
`25` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·252 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341320

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 13, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 252

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (13, 1), (4, 2),
   (20, 1), (3, 3), (4, 3), (3, 4), (13, 2),
   (3, 5), (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (13, 1), (4, 2),
   (20, 1), (3, 3), (4, 3), (3, 4), (13, 2),
   (3, 5), (4, 4), (20, 2), (3, 6), (4, 5),
   (3, 7), (13, 3), (4, 6), (3, 8), (20, 3),
   (4, 7), (3, 9), (13, 4), (3, 10), (4, 8),
   (20, 4), (3, 11), (4, 9), (13, 5), (3, 12),
   (4, 10), (3, 13), (20, 5), (4, 11), (3, 14),
   (13, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 653 + 252 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     635, 651, 636, 652, 659, 637, 638, 654, 675, 639, 655, 705,
     706, 663, 666, 707, 1037, 667, 682, 668, 689, 683, 669, 670,
     691, 714, 671, 686, 715, 693, 687, 723, 738, 695, 698, 739,
     725, 699, 811, 700, 727, 730, 701, 702, 731, 746, 703, 753,
     747, 733, 734, 755, 867, 735, 750, 1130, 757, 751, 858, 829,
     759, 762, 874, 831]
  , [     763, 875, 764, 862, 883, 765, 766, 878, 1162, 767, 879, 902,
     1148, 887, 890, 906, 1150, 891, 907, 892, 908, 915, 893, 894,
     910, 931, 895, 911, 961, 962, 919, 922, 963, 1182, 923, 938,
     924, 945, 939, 925, 926, 947, 970, 927, 942, 971, 949, 943,
     979, 994, 951, 954, 995, 981, 955, 1258, 956, 983, 986, 957,
     958, 987, 1002, 959]
  , [     1009, 1003, 989, 990, 1011, 1341, 991, 1006, 1386, 1013, 1007, 1387,
     1276, 1015, 1018, 1277, 1278, 1019, 2365, 1020, 1391, 1414, 1021, 1022,
     1402, 1418, 1023, 1403, 1419, 1404, 1420, 1427, 1405, 1406, 1422, 1443,
     1407, 1423, 1473, 1474, 1431, 1434, 1475, 2444, 1435, 1450, 1436, 1457,
     1451, 1437, 1438, 1459, 1482, 1439, 1454, 1483, 1461, 1455, 1491, 1506,
     1463, 1466, 1507, 1493]
  , [     1467, 1562, 1468, 1495, 1498, 1469, 1470, 1499, 1514, 1471, 1521, 1515,
     1501, 1502, 1523, 1611, 1503, 1518, 1619, 1525, 1519, 1594, 1635, 1527,
     1530, 2525, 1596, 1531, 1626, 1532, 1598, 1627, 1533, 1534, 1649, 1643,
     1535, 1630, 1651, 1667, 1631, 1646, 2556, 1653, 1647, 1670, 2558, 1655,
     1658, 1674, 2654, 1659, 1675, 1660, 1676, 1683, 1661, 1662, 1678, 1699,
     1663, 1679, 1729, 1730]
  , [     1687, 1690, 1731, 2700, 1691, 1706, 1692, 1713, 1707, 1693, 1694, 1715,
     1738, 1695, 1710, 1739, 1717, 1711, 1747, 1762, 1719, 1722, 1763, 1749,
     1723, 1835, 1724, 1751, 1754, 1725, 1726, 1755, 1770, 1727, 1777, 1771,
     1757, 1758, 1779, 1891, 1759, 1774, 2749, 1781, 1775, 1882, 1853, 1783,
     1786, 1898, 1855, 1787, 1899, 1788, 1886, 1907, 1789, 1790, 1902, 2877,
     1791, 1903, 1926, 2879]
  , [     1911, 1914, 1930, 2910, 1915, 1931, 1916, 1932, 1939, 1917, 1918, 1934,
     1955, 1919, 1935, 1985, 1986, 1943, 1946, 1987, 2956, 1947, 1962, 1948,
     1969, 1963, 1949, 1950, 1971, 1994, 1951, 1966, 1995, 1973, 1967, 2003,
     2018, 1975, 1978, 2019, 2005, 1979, 3018, 1980, 2007, 2010, 1981, 1982,
     2011, 2026, 1983, 2033, 2027, 2013, 2014, 2035, 3004, 2015, 2030, 3005,
     2037, 2031, 3050, 3007]
  , [     2039, 2042, 3037, 3038, 2043, 3389, 2044, 3054, 3434, 2045, 2046, 3435,
     3324, 2047, 3066, 3325, 3326, 3067]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 402,
    maskSum lsU (getMask i) = i + 252 := by decide

theorem M_ok : ∀ i ∈ Finset.range 402,
    maskSum lsU (getMask i) = i + 252 := by
  intro i hi
  have hi' : i < 402 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 252 ≤ n → n ≤ 653 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 252), ?_⟩
  have h := M_ok (n - 252) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 252 ≤ n → n + 252 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 252 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 252 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (252 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base341320
