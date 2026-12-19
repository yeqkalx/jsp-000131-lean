import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 12, 17, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 12, 17, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `462` entries for the `12` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·228 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38121720

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 12, 17, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 228

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (17, 1),
   (20, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (3, 5), (17, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (17, 1),
   (20, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (3, 5), (17, 2), (20, 2), (8, 3), (3, 6),
   (12, 3), (3, 7), (8, 4), (17, 3), (3, 8),
   (20, 3), (3, 9), (12, 4), (8, 5), (3, 10),
   (17, 4), (20, 4), (3, 11), (12, 5), (8, 6),
   (3, 12), (17, 5), (3, 13), (8, 7), (12, 6),
   (20, 5), (3, 14), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 689 + 228 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     631, 503, 508, 635, 507, 509, 660, 704, 659, 638, 510, 675,
     639, 511, 662, 681, 708, 663, 668, 709, 667, 669, 713, 683,
     685, 690, 670, 711, 691, 671, 715, 717, 687, 724, 694, 723,
     718, 695, 700, 719, 699, 701, 745, 798, 727, 732, 702, 731,
     733, 703, 747, 749, 754, 734, 823, 755, 735, 827, 829, 751,
     1074, 758, 860, 830]
  , [     759, 764, 831, 763, 765, 882, 862, 1102, 883, 766, 1103, 1083,
     767, 1129, 886, 1111, 1116, 887, 892, 1117, 891, 893, 914, 916,
     960, 915, 894, 961, 931, 895, 1135, 918, 937, 964, 919, 924,
     965, 923, 925, 969, 939, 941, 946, 926, 967, 947, 927, 971,
     973, 943, 980, 950, 979, 974, 951, 956, 975, 955, 957, 1001,
     1202, 983, 988, 958]
  , [     987, 989, 959, 1003, 1005, 1010, 990, 1230, 1011, 991, 1231, 1211,
     1007, 1257, 1014, 1239, 1244, 1015, 1020, 1245, 1019, 1021, 1261, 1266,
     1246, 1335, 1022, 1247, 1339, 1023, 1263, 1536, 1270, 1372, 1342, 1271,
     1276, 1343, 1275, 1277, 1394, 1374, 1539, 1395, 1278, 2227, 1545, 1279,
     1542, 1398, 2260, 1543, 1399, 1404, 1547, 1403, 1405, 1426, 1428, 1472,
     1427, 1406, 1473, 1443]
  , [     1407, 1558, 1430, 1449, 1476, 1431, 1436, 1477, 1435, 1437, 1481, 1451,
     1453, 1458, 1438, 1479, 1459, 1439, 1483, 1485, 1455, 1492, 1462, 1491,
     1486, 1463, 1468, 1487, 1467, 1469, 1513, 1623, 1495, 1500, 1470, 1499,
     1501, 1471, 1515, 1517, 1522, 1502, 1651, 1523, 1503, 2467, 1647, 1519,
     1654, 1526, 2500, 1655, 1527, 1532, 1659, 1531, 1533, 1684, 1728, 1683,
     1662, 1534, 1699, 1663]
  , [     1535, 1686, 1705, 1732, 1687, 1692, 1733, 1691, 1693, 1737, 1707, 1709,
     1714, 1694, 1735, 1715, 1695, 1739, 1741, 1711, 1748, 1718, 1747, 1742,
     1719, 1724, 1743, 1723, 1725, 1769, 1822, 1751, 1756, 1726, 1755, 1757,
     1727, 1771, 1773, 1778, 1758, 1847, 1779, 1759, 1851, 1853, 1775, 2710,
     1782, 1884, 1854, 1783, 1788, 1855, 1787, 1789, 1906, 1886, 2738, 1907,
     1790, 2739, 2719, 1791]
  , [     2765, 1910, 2772, 2742, 1911, 1916, 2743, 1915, 1917, 1938, 1940, 1984,
     1939, 1918, 1985, 1955, 1919, 2781, 1942, 1961, 1988, 1943, 1948, 1989,
     1947, 1949, 1993, 1963, 1965, 1970, 1950, 1991, 1971, 1951, 1995, 1997,
     1967, 2004, 1974, 2003, 1998, 1975, 1980, 1999, 1979, 1981, 2025, 2934,
     2007, 2012, 1982, 2011, 2013, 1983, 2027, 2029, 2034, 2014, 2963, 2035,
     2015, 2979, 2943, 2031]
  , [     2966, 2038, 3012, 2967, 2039, 2044, 2971, 2043, 2045, 2987, 2989, 2994,
     2974, 2046, 2995, 2975, 2047, 3021, 2991, 3028, 2998, 3027, 3022, 2999,
     3004, 3023, 3003, 3005, 3049, 3250, 3031, 3036, 3006, 3035, 3037, 3007,
     3051, 3053, 3058, 3038, 3278, 3059, 3039, 3279, 3259, 3055, 3305, 3062,
     3287, 3292, 3063, 3068, 3293, 3067, 3069, 3309, 3314, 3294, 3383, 3070,
     3295, 3387, 3071, 3311]
  , [     3584, 3318, 3420, 3390, 3319, 3324, 3391, 3323, 3325, 3442, 3422, 3587,
     3443, 3326]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 462,
    maskSum lsU (getMask i) = i + 228 := by decide

theorem M_ok : ∀ i ∈ Finset.range 462,
    maskSum lsU (getMask i) = i + 228 := by
  intro i hi
  have hi' : i < 462 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 228 ≤ n → n ≤ 689 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base38121720
