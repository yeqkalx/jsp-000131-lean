import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 15, 18, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 15, 18, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `363` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·217 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35151820

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 15, 18, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 217

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (15, 1), (18, 1),
   (20, 1), (5, 2), (3, 3), (3, 4), (5, 3),
   (15, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (15, 1), (18, 1),
   (20, 1), (5, 2), (3, 3), (3, 4), (5, 3),
   (15, 2), (3, 5), (18, 2), (20, 2), (5, 4),
   (3, 6), (3, 7), (5, 5), (15, 3), (18, 3),
   (3, 8), (20, 3), (5, 6), (3, 9), (15, 4),
   (3, 10), (5, 7), (18, 4), (20, 4), (3, 11),
   (5, 8), (3, 12), (15, 5), (3, 13), (18, 5),
   (5, 9), (20, 5), (3, 14), (5, 10), (15, 6),
   (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 579 + 217 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     638, 731, 702, 639, 748, 703, 755, 734, 1024, 750, 735, 1025,
     751, 760, 802, 759, 761, 803, 762, 789, 1029, 763, 764, 806,
     791, 765, 807, 766, 838, 810, 767, 796, 811, 812, 797, 819,
     798, 843, 814, 799, 851, 815, 824, 846, 823, 825, 847, 826,
     870, 855, 827, 828, 858, 935, 829, 859, 830, 875, 876, 831,
     883, 862, 947, 878]
  , [     863, 942, 879, 888, 943, 887, 889, 951, 890, 975, 954, 891,
     892, 955, 956, 893, 1118, 894, 987, 958, 895, 1004, 959, 1011,
     990, 1145, 1006, 991, 1231, 1007, 1016, 1148, 1015, 1017, 1149, 1018,
     1150, 1243, 1019, 1020, 1260, 1215, 1021, 1246, 1022, 1262, 1247, 1023,
     1263, 1272, 1314, 1271, 1273, 1315, 1274, 1301, 2238, 1275, 1276, 1318,
     1303, 1277, 1319, 1278]
  , [     1350, 1322, 1279, 1308, 1323, 1324, 1309, 1331, 1310, 1355, 1326, 1311,
     1363, 1327, 1336, 1358, 1335, 1337, 1359, 1338, 1382, 1367, 1339, 1340,
     1370, 1447, 1341, 1371, 1342, 1387, 1388, 1343, 1395, 1374, 1459, 1390,
     1375, 1454, 1391, 1400, 1455, 1399, 1401, 1463, 1402, 1487, 1466, 1403,
     1404, 1467, 1468, 1405, 1566, 1406, 1499, 1470, 1407, 1516, 1471, 1523,
     1502, 1593, 1518, 1503]
  , [     1638, 1519, 1528, 1596, 1527, 1529, 1597, 1530, 1598, 1643, 1531, 1532,
     1651, 1630, 1533, 1646, 1534, 1710, 1647, 1535, 1711, 1655, 1657, 1719,
     1658, 1743, 1722, 1659, 1660, 1723, 1724, 1661, 2557, 1662, 1755, 1726,
     1663, 1772, 1727, 1779, 1758, 2743, 1774, 1759, 2746, 1775, 1784, 1826,
     1783, 1785, 1827, 1786, 1813, 2750, 1787, 1788, 1830, 1815, 1789, 1831,
     1790, 1862, 1834, 1791]
  , [     1820, 1835, 1836, 1821, 1843, 1822, 1867, 1838, 1823, 1875, 1839, 1848,
     1870, 1847, 1849, 1871, 1850, 1894, 1879, 1851, 1852, 1882, 1959, 1853,
     1883, 1854, 1899, 1900, 1855, 1907, 1886, 1971, 1902, 1887, 1966, 1903,
     1912, 1967, 1911, 1913, 1975, 1914, 1999, 1978, 1915, 1916, 1979, 1980,
     1917, 2995, 1918, 2011, 1982, 1919, 2028, 1983, 2035, 2014, 2999, 2030,
     2015, 3002, 2031, 2040]
  , [     3003, 2039, 2041, 3166, 2042, 3035, 3006, 2043, 2044, 3007, 3059, 2045,
     3193, 2046, 3039, 3279, 2047, 3064, 3196, 3063, 3065, 3197, 3066, 3198,
     3291, 3067, 3068, 3308, 3263, 3069, 3294, 3070, 3310, 3295, 3071, 3311,
     3320, 3362, 3319, 3321, 3363, 3322, 3349]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 363,
    maskSum lsU (getMask i) = i + 217 := by decide

theorem M_ok : ∀ i ∈ Finset.range 363,
    maskSum lsU (getMask i) = i + 217 := by
  intro i hi
  have hi' : i < 363 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 217 ≤ n → n ≤ 579 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 217), ?_⟩
  have h := M_ok (n - 217) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 217 ≤ n → n + 217 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 217 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 217 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (217 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base35151820
