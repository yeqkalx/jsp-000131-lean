import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 13, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 13, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `425` entries for the `12` smallest labels of the row; the remaining
`25` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·240 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341319

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 13, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 240

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (13, 1), (4, 2),
   (19, 1), (3, 3), (4, 3), (3, 4), (13, 2),
   (3, 5), (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (13, 1), (4, 2),
   (19, 1), (3, 3), (4, 3), (3, 4), (13, 2),
   (3, 5), (4, 4), (19, 2), (3, 6), (4, 5),
   (3, 7), (13, 3), (4, 6), (3, 8), (19, 3),
   (4, 7), (3, 9), (13, 4), (3, 10), (4, 8),
   (19, 4), (3, 11), (4, 9), (13, 5), (3, 12),
   (4, 10), (3, 13), (19, 5), (4, 11), (3, 14),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 664 + 240 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     621, 607, 644, 629, 623, 645, 646, 631, 634, 647, 650, 635,
     657, 636, 770, 652, 637, 638, 653, 654, 639, 661, 655, 705,
     677, 663, 666, 707, 679, 667, 779, 668, 683, 710, 669, 670,
     711, 685, 671, 721, 693, 687, 716, 723, 695, 698, 718, 1069,
     699, 719, 700, 741, 727, 701, 702, 743, 731, 703, 732, 747,
     851, 733, 734, 846]
  , [     749, 735, 847, 757, 751, 855, 829, 759, 762, 859, 831, 763,
     875, 764, 861, 862, 765, 766, 863, 900, 767, 879, 901, 902,
     887, 890, 903, 906, 891, 913, 892, 1173, 908, 893, 894, 909,
     910, 895, 917, 911, 961, 933, 919, 922, 963, 935, 923, 1197,
     924, 939, 966, 925, 926, 967, 941, 927, 977, 949, 943, 972,
     979, 951, 954, 974]
  , [     1214, 955, 975, 956, 997, 983, 957, 958, 999, 987, 959, 988,
     1003, 1269, 989, 990, 1341, 1005, 991, 1371, 1013, 1007, 1387, 1276,
     1015, 1018, 1277, 1278, 1019, 1412, 1020, 1391, 1413, 1021, 1022, 1402,
     1415, 1023, 1403, 1425, 1404, 2399, 1420, 1405, 1406, 1421, 1422, 1407,
     1429, 1423, 1473, 1445, 1431, 1434, 1475, 1447, 1435, 1542, 1436, 1451,
     1478, 1437, 1438, 1479]
  , [     1453, 1439, 1489, 1461, 1455, 1484, 1491, 1463, 1466, 1486, 1601, 1467,
     1487, 1468, 1509, 1495, 1469, 1470, 1511, 1499, 1471, 1500, 1515, 1607,
     1501, 1502, 1617, 1517, 1503, 1612, 1525, 1519, 1594, 1614, 1527, 1530,
     1615, 1596, 1531, 1623, 1532, 1598, 1639, 1533, 1534, 1628, 1643, 1535,
     1629, 1630, 2620, 1645, 1631, 1668, 1653, 1647, 1669, 1670, 1655, 1658,
     1671, 1674, 1659, 1681]
  , [     1660, 1794, 1676, 1661, 1662, 1677, 1678, 1663, 1685, 1679, 1729, 1701,
     1687, 1690, 1731, 1703, 1691, 1803, 1692, 1707, 1734, 1693, 1694, 1735,
     1709, 1695, 1745, 1717, 1711, 1740, 1747, 1719, 1722, 1742, 2717, 1723,
     1743, 1724, 1765, 1751, 1725, 1726, 1767, 1755, 1727, 1756, 1771, 1875,
     1757, 1758, 1870, 1773, 1759, 1871, 1781, 1775, 1879, 1853, 1783, 1786,
     1883, 1855, 1787, 1899]
  , [     1788, 1885, 1886, 1789, 1790, 1887, 1924, 1791, 1903, 1925, 1926, 1911,
     1914, 1927, 1930, 1915, 1937, 1916, 2911, 1932, 1917, 1918, 1933, 1934,
     1919, 1941, 1935, 1985, 1957, 1943, 1946, 1987, 1959, 1947, 2942, 1948,
     1963, 1990, 1949, 1950, 1991, 1965, 1951, 2001, 1973, 1967, 1996, 2003,
     1975, 1978, 1998, 2973, 1979, 1999, 1980, 2021, 2007, 1981, 1982, 2023,
     2011, 1983, 2012, 2027]
  , [     3262, 2013, 2014, 3004, 2029, 2015, 3005, 2037, 2031, 3035, 3007, 2039,
     2042, 3317, 3037, 2043, 3389, 2044, 3039, 3419, 2045, 2046, 3435, 3324,
     2047, 3066, 3325, 3326, 3067, 3460, 3068, 3439, 3461, 3069, 3070, 3450,
     3463, 3071, 3451, 3473, 3452]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 425,
    maskSum lsU (getMask i) = i + 240 := by decide

theorem M_ok : ∀ i ∈ Finset.range 425,
    maskSum lsU (getMask i) = i + 240 := by
  intro i hi
  have hi' : i < 425 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 240 ≤ n → n ≤ 664 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 240), ?_⟩
  have h := M_ok (n - 240) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 240 ≤ n → n + 240 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 240 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 240 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (240 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base341319
