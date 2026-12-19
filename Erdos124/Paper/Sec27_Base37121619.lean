import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 12, 16, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 12, 16, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `413` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·227 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37121619

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 12, 16, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 227

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (16, 1),
   (19, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (3, 5), (16, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (16, 1),
   (19, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (3, 5), (16, 2), (7, 3), (19, 2), (3, 6),
   (12, 3), (3, 7), (7, 4), (16, 3), (3, 8),
   (19, 3), (7, 5), (3, 9), (12, 4), (3, 10),
   (16, 4), (7, 6), (19, 4), (3, 11), (12, 5),
   (3, 12), (7, 7), (16, 5), (3, 13), (19, 5),
   (12, 6), (3, 14), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 639 + 227 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     636, 635, 708, 637, 667, 709, 669, 638, 690, 685, 639, 691,
     711, 671, 716, 715, 687, 694, 724, 723, 695, 718, 700, 699,
     719, 701, 782, 745, 727, 702, 732, 731, 703, 733, 747, 754,
     749, 734, 755, 811, 735, 813, 798, 751, 758, 799, 844, 759,
     815, 764, 763, 851, 765, 846, 828, 827, 766, 829, 1074, 767,
     855, 830, 860, 859]
  , [     831, 861, 875, 882, 877, 862, 883, 909, 863, 915, 960, 879,
     886, 961, 911, 887, 1116, 892, 891, 964, 893, 923, 965, 925,
     894, 946, 941, 895, 947, 967, 927, 972, 971, 943, 950, 980,
     979, 951, 974, 956, 955, 975, 957, 1202, 1001, 983, 958, 988,
     987, 959, 989, 1003, 1010, 1005, 990, 1011, 1230, 991, 1211, 1231,
     1007, 1014, 1257, 1239]
  , [     1015, 1244, 1020, 1019, 1245, 1021, 1266, 1261, 1246, 1022, 1323, 1247,
     1023, 1310, 1263, 1270, 1311, 1356, 1271, 1327, 1276, 1275, 1363, 1277,
     1358, 1340, 1339, 1278, 1341, 2335, 1279, 1367, 1342, 1372, 1371, 1343,
     1373, 1387, 1394, 1389, 1374, 1395, 1421, 1375, 1427, 1472, 1391, 1398,
     1473, 1423, 1399, 1543, 1404, 1403, 1476, 1405, 1435, 1477, 1437, 1406,
     1458, 1453, 1407, 1459]
  , [     1479, 1439, 1484, 1483, 1455, 1462, 1492, 1491, 1463, 1486, 1468, 1467,
     1487, 1469, 1607, 1513, 1495, 1470, 1500, 1499, 1471, 1501, 1515, 1522,
     1517, 1502, 1523, 1597, 1503, 1641, 1623, 1519, 1526, 1627, 1599, 1527,
     1643, 1532, 1531, 1630, 1533, 1677, 1631, 1683, 1534, 1647, 1654, 1535,
     1679, 1655, 2556, 1660, 1659, 1732, 1661, 1691, 1733, 1693, 1662, 1714,
     1709, 1663, 1715, 1735]
  , [     1695, 1740, 1739, 1711, 1718, 1748, 1747, 1719, 1742, 1724, 1723, 1743,
     1725, 1806, 1769, 1751, 1726, 1756, 1755, 1727, 1757, 1771, 1778, 1773,
     1758, 1779, 1835, 1759, 1837, 1822, 1775, 1782, 1823, 1868, 1783, 1839,
     1788, 1787, 1875, 1789, 1870, 1852, 1851, 1790, 1853, 2847, 1791, 1879,
     1854, 1884, 1883, 1855, 1885, 1899, 1906, 1901, 1886, 1907, 1933, 1887,
     1939, 1984, 1903, 1910]
  , [     1985, 1935, 1911, 2930, 1916, 1915, 1988, 1917, 1947, 1989, 1949, 1918,
     1970, 1965, 1919, 1971, 1991, 1951, 1996, 1995, 1967, 1974, 2004, 2003,
     1975, 1998, 1980, 1979, 1999, 1981, 2975, 2025, 2007, 1982, 2012, 2011,
     1983, 2013, 2027, 2034, 2029, 2014, 2035, 3250, 2015, 3031, 3006, 2031,
     2038, 3007, 3037, 2039, 3058, 2044, 2043, 3059, 2045, 3039, 3259, 3279,
     2046, 3062, 3305, 2047]
  , [     3063, 3292, 3068, 3067, 3293, 3069, 3314, 3309, 3294, 3070, 3371, 3295,
     3071, 3358, 3311, 3318, 3359, 3404, 3319, 3375, 3324, 3323, 3411, 3325,
     3406, 3388, 3387, 3326, 3389]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 413,
    maskSum lsU (getMask i) = i + 227 := by decide

theorem M_ok : ∀ i ∈ Finset.range 413,
    maskSum lsU (getMask i) = i + 227 := by
  intro i hi
  have hi' : i < 413 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 227 ≤ n → n ≤ 639 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 227), ?_⟩
  have h := M_ok (n - 227) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 227 ≤ n → n + 227 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 227 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 227 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (227 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37121619
