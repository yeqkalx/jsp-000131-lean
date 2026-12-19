import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 13, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 13, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `406` entries for the `12` smallest labels of the row; the remaining
`25` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·249 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341318

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 13, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 249

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (13, 1), (4, 2),
   (18, 1), (3, 3), (4, 3), (3, 4), (13, 2),
   (3, 5), (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (13, 1), (4, 2),
   (18, 1), (3, 3), (4, 3), (3, 4), (13, 2),
   (3, 5), (4, 4), (18, 2), (3, 6), (4, 5),
   (3, 7), (13, 3), (4, 6), (18, 3), (3, 8),
   (4, 7), (3, 9), (13, 4), (3, 10), (4, 8),
   (18, 4), (3, 11), (4, 9), (13, 5), (3, 12),
   (4, 10), (3, 13), (18, 5), (4, 11), (3, 14),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 654 + 249 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     647, 635, 672, 636, 651, 673, 637, 638, 771, 653, 639, 676,
     661, 655, 677, 678, 663, 666, 679, 682, 667, 689, 668, 709,
     684, 669, 670, 685, 686, 671, 693, 687, 737, 716, 695, 698,
     717, 718, 699, 725, 700, 741, 742, 701, 702, 743, 746, 703,
     753, 732, 844, 748, 733, 734, 749, 750, 735, 757, 751, 870,
     829, 759, 762, 874]
  , [     831, 763, 860, 764, 876, 861, 765, 766, 878, 863, 767, 879,
     1184, 901, 887, 890, 1149, 903, 891, 928, 892, 907, 929, 893,
     894, 1190, 909, 895, 932, 917, 911, 933, 934, 919, 922, 935,
     938, 923, 945, 924, 965, 940, 925, 926, 941, 942, 927, 949,
     943, 993, 972, 951, 954, 973, 974, 955, 981, 956, 997, 998,
     957, 958, 999, 1002]
  , [     959, 1009, 988, 1269, 1004, 989, 990, 1005, 1006, 991, 1013, 1007,
     1372, 1276, 1015, 1018, 1277, 1278, 1019, 1375, 1020, 1391, 2410, 1021,
     1022, 1402, 2300, 1023, 1403, 1440, 1404, 1419, 1441, 1405, 1406, 1536,
     1421, 1407, 1444, 1429, 1423, 1445, 1446, 1431, 1434, 1447, 1450, 1435,
     1457, 1436, 1477, 1452, 1437, 1438, 1453, 1454, 1439, 1461, 1455, 1505,
     1484, 1463, 1466, 1485]
  , [     1486, 1467, 1493, 1468, 1509, 1510, 1469, 1470, 1511, 1514, 1471, 1521,
     1500, 1566, 1516, 1501, 1502, 1517, 1518, 1503, 1525, 1519, 1594, 1613,
     1527, 1530, 1621, 1596, 1531, 1638, 1532, 1598, 1639, 1533, 1534, 1649,
     1628, 1535, 1644, 1629, 1630, 1645, 1646, 1631, 1653, 1647, 2557, 1669,
     1655, 1658, 2559, 1671, 1659, 1696, 1660, 1675, 1697, 1661, 1662, 1795,
     1677, 1663, 1700, 1685]
  , [     1679, 1701, 1702, 1687, 1690, 1703, 1706, 1691, 1713, 1692, 1733, 1708,
     1693, 1694, 1709, 1710, 1695, 1717, 1711, 1761, 1740, 1719, 1722, 1741,
     1742, 1723, 1749, 1724, 1765, 1766, 1725, 1726, 1767, 1770, 1727, 1777,
     1756, 1868, 1772, 1757, 1758, 1773, 1774, 1759, 1781, 1775, 1894, 1853,
     1783, 1786, 1898, 1855, 1787, 1884, 1788, 1900, 1885, 1789, 1790, 1902,
     1887, 1791, 1903, 2922]
  , [     1925, 1911, 1914, 2812, 1927, 1915, 1952, 1916, 1931, 1953, 1917, 1918,
     3232, 1933, 1919, 1956, 1941, 1935, 1957, 1958, 1943, 1946, 1959, 1962,
     1947, 1969, 1948, 1989, 1964, 1949, 1950, 1965, 1966, 1951, 1973, 1967,
     2017, 1996, 1975, 1978, 1997, 1998, 1979, 2005, 1980, 2021, 2022, 1981,
     1982, 2023, 2026, 1983, 2033, 2012, 3022, 2028, 2013, 2014, 2029, 2030,
     2015, 2037, 2031, 3050]
  , [     3007, 2039, 2042, 3317, 3052, 2043, 3038, 2044, 3054, 3039, 2045, 2046,
     3420, 3324, 2047, 3066, 3325, 3326, 3067, 3423, 3068, 3439]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 406,
    maskSum lsU (getMask i) = i + 249 := by decide

theorem M_ok : ∀ i ∈ Finset.range 406,
    maskSum lsU (getMask i) = i + 249 := by
  intro i hi
  have hi' : i < 406 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 249 ≤ n → n ≤ 654 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base341318
