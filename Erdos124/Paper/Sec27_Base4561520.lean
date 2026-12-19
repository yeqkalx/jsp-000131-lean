import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 6, 15, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 6, 15, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `388` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·185 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4561520

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 6, 15, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 185

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (6, 1), (15, 1), (4, 2),
   (20, 1), (5, 2), (6, 2), (4, 3), (5, 3),
   (6, 3), (15, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (6, 1), (15, 1), (4, 2),
   (20, 1), (5, 2), (6, 2), (4, 3), (5, 3),
   (6, 3), (15, 2), (4, 4), (20, 2), (5, 4),
   (4, 5), (6, 4), (5, 5), (15, 3), (4, 6),
   (6, 5), (20, 3), (5, 6), (4, 7), (6, 6),
   (15, 4), (4, 8), (5, 7), (20, 4), (4, 9),
   (6, 7), (5, 8), (15, 5), (4, 10), (6, 8),
   (5, 9), (20, 5), (4, 11), (5, 10), (6, 9),
   (15, 6)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 572 + 185 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     507, 509, 510, 662, 617, 603, 511, 606, 769, 619, 621, 607,
     630, 668, 773, 623, 631, 669, 670, 775, 633, 634, 636, 694,
     778, 635, 637, 638, 726, 781, 739, 639, 698, 700, 783, 791,
     699, 701, 702, 793, 745, 731, 703, 734, 795, 747, 749, 735,
     758, 813, 799, 751, 759, 843, 815, 823, 761, 762, 764, 825,
     826, 763, 765, 766]
  , [     827, 829, 830, 767, 873, 859, 831, 862, 1053, 875, 877, 863,
     886, 924, 1078, 879, 887, 925, 926, 1110, 889, 890, 892, 950,
     1084, 891, 893, 894, 982, 1086, 995, 895, 954, 956, 1118, 1281,
     955, 957, 958, 1142, 1001, 987, 959, 990, 1181, 1003, 1005, 991,
     1014, 1148, 1206, 1007, 1015, 1149, 1150, 1238, 1017, 1018, 1020, 1210,
     1212, 1019, 1021, 1022]
  , [     1213, 1214, 1305, 1023, 1243, 1215, 1246, 1307, 1259, 1261, 1247, 1270,
     1325, 1311, 1263, 1271, 1355, 1327, 1335, 1273, 1274, 1276, 1337, 1338,
     1275, 1277, 1278, 1339, 1341, 1342, 1279, 1385, 1371, 1343, 1374, 2302,
     1387, 1389, 1375, 1398, 1436, 2395, 1391, 1399, 1437, 1438, 2413, 1401,
     1402, 1404, 1462, 2415, 1403, 1405, 1406, 1494, 2425, 1507, 1407, 1466,
     1468, 2427, 1603, 1467]
  , [     1469, 1470, 2531, 1513, 1499, 1471, 1502, 2627, 1515, 1517, 1503, 1526,
     2537, 1611, 1519, 1527, 1622, 2539, 1635, 1529, 1530, 1532, 1684, 2543,
     1531, 1533, 1534, 1686, 1641, 1627, 1535, 1630, 1793, 1643, 1645, 1631,
     1654, 1692, 1797, 1647, 1655, 1693, 1694, 1799, 1657, 1658, 1660, 1718,
     1802, 1659, 1661, 1662, 1750, 1805, 1763, 1663, 1722, 1724, 1807, 1815,
     1723, 1725, 1726, 1817]
  , [     1769, 1755, 1727, 1758, 1819, 1771, 1773, 1759, 1782, 1837, 1823, 1775,
     1783, 1867, 1839, 1847, 1785, 1786, 1788, 1849, 1850, 1787, 1789, 1790,
     1851, 1853, 1854, 1791, 1897, 1883, 1855, 1886, 2814, 1899, 1901, 1887,
     1910, 1948, 2907, 1903, 1911, 1949, 1950, 2925, 1913, 1914, 1916, 1974,
     2927, 1915, 1917, 1918, 2006, 2937, 2019, 1919, 1978, 1980, 2939, 2941,
     1979, 1981, 1982, 3043]
  , [     2025, 2011, 1983, 2014, 3329, 2027, 2029, 2015, 2038, 3049, 3035, 2031,
     2039, 3229, 3051, 3053, 2041, 2042, 2044, 3254, 3055, 2043, 2045, 2046,
     3286, 3065, 3066, 2047, 3258, 3260, 3067, 3069, 3070, 3261, 3262, 3353,
     3071, 3291, 3263, 3294, 3355, 3307, 3309, 3295, 3318, 3373, 3359, 3311,
     3319, 3403, 3375, 3383, 3321, 3322, 3324, 3385, 3386, 3323, 3325, 3326,
     3387, 3389, 3390, 3327]
  , [     3433, 3419, 3391, 3422]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 388,
    maskSum lsU (getMask i) = i + 185 := by decide

theorem M_ok : ∀ i ∈ Finset.range 388,
    maskSum lsU (getMask i) = i + 185 := by
  intro i hi
  have hi' : i < 388 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 185 ≤ n → n ≤ 572 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 185), ?_⟩
  have h := M_ok (n - 185) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 185 ≤ n → n + 185 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 185 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 185 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (185 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4561520
