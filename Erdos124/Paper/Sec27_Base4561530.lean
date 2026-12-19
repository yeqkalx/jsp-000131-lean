import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 6, 15, 30}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 6, 15, 30}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `410` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·179 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4561530

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 6, 15, 30}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 179

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (6, 1), (15, 1), (4, 2),
   (5, 2), (30, 1), (6, 2), (4, 3), (5, 3),
   (6, 3), (15, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (6, 1), (15, 1), (4, 2),
   (5, 2), (30, 1), (6, 2), (4, 3), (5, 3),
   (6, 3), (15, 2), (4, 4), (5, 4), (30, 2),
   (4, 5), (6, 4), (5, 5), (15, 3), (4, 6),
   (6, 5), (5, 6), (4, 7), (30, 3), (6, 6),
   (15, 4), (4, 8), (5, 7), (4, 9), (6, 7),
   (5, 8), (15, 5), (30, 4), (4, 10), (6, 8),
   (5, 9), (4, 11), (5, 10), (6, 9), (15, 6)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 588 + 179 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     491, 493, 494, 502, 660, 609, 495, 503, 572, 662, 611, 505,
     506, 508, 769, 770, 507, 509, 510, 668, 617, 618, 511, 628,
     670, 619, 621, 622, 630, 692, 778, 623, 631, 686, 694, 781,
     633, 634, 636, 726, 783, 635, 637, 638, 700, 793, 739, 639,
     701, 702, 795, 797, 731, 703, 734, 810, 745, 746, 735, 756,
     813, 747, 749, 750]
  , [     758, 815, 823, 751, 759, 865, 825, 826, 761, 762, 764, 827,
     829, 763, 765, 766, 859, 831, 862, 767, 873, 874, 863, 884,
     926, 875, 877, 878, 886, 948, 1110, 879, 887, 942, 950, 1084,
     889, 890, 892, 982, 1086, 891, 893, 894, 956, 1118, 995, 895,
     957, 958, 1140, 1182, 987, 959, 990, 1142, 1001, 1002, 991, 1012,
     1198, 1003, 1005, 1006]
  , [     1014, 1148, 1238, 1007, 1015, 1149, 1150, 1212, 1017, 1018, 1020, 1213,
     1214, 1019, 1021, 1022, 1215, 1246, 1322, 1023, 1258, 1247, 1268, 1325,
     1259, 1261, 1262, 1270, 1327, 1335, 1263, 1271, 1377, 1337, 1338, 1273,
     1274, 1276, 1339, 1341, 1275, 1277, 1278, 1371, 1343, 1374, 1279, 1385,
     1386, 1375, 1396, 1438, 1387, 1389, 1390, 1398, 1460, 2410, 1391, 1399,
     1454, 1462, 2413, 1401]
  , [     1402, 1404, 1494, 2415, 1403, 1405, 1406, 1468, 2425, 1507, 1407, 1469,
     1470, 2427, 1577, 1499, 1471, 1502, 2531, 1513, 1514, 1503, 1524, 2601,
     1515, 1517, 1518, 1526, 1684, 1633, 1519, 1527, 1596, 1686, 1635, 1529,
     1530, 1532, 1793, 1794, 1531, 1533, 1534, 1692, 1641, 1642, 1535, 1652,
     1694, 1643, 1645, 1646, 1654, 1716, 1802, 1647, 1655, 1710, 1718, 1805,
     1657, 1658, 1660, 1750]
  , [     1807, 1659, 1661, 1662, 1724, 1817, 1763, 1663, 1725, 1726, 1819, 1821,
     1755, 1727, 1758, 1834, 1769, 1770, 1759, 1780, 1837, 1771, 1773, 1774,
     1782, 1839, 1847, 1775, 1783, 1889, 1849, 1850, 1785, 1786, 1788, 1851,
     1853, 1787, 1789, 1790, 1883, 1855, 1886, 1791, 1897, 1898, 1887, 1908,
     1950, 1899, 1901, 1902, 1910, 1972, 2922, 1903, 1911, 1966, 1974, 2925,
     1913, 1914, 1916, 2006]
  , [     2927, 1915, 1917, 1918, 1980, 2937, 2019, 1919, 1981, 1982, 2939, 2941,
     2011, 1983, 2014, 3043, 2025, 2026, 2015, 2036, 3230, 2027, 2029, 2030,
     2038, 3049, 3050, 2031, 2039, 3246, 3051, 3053, 2041, 2042, 2044, 3286,
     3055, 2043, 2045, 2046, 3260, 3065, 3066, 2047, 3261, 3262, 3067, 3069,
     3070, 3263, 3294, 3370, 3071, 3306, 3295, 3316, 3373, 3307, 3309, 3310,
     3318, 3375, 3383, 3311]
  , [     3319, 3425, 3385, 3386, 3321, 3322, 3324, 3387, 3389, 3323, 3325, 3326,
     3419, 3391, 3422, 3327, 3433, 3434, 3423, 3444, 3486, 3435, 3437, 3438,
     3446, 3508]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 410,
    maskSum lsU (getMask i) = i + 179 := by decide

theorem M_ok : ∀ i ∈ Finset.range 410,
    maskSum lsU (getMask i) = i + 179 := by
  intro i hi
  have hi' : i < 410 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 179 ≤ n → n ≤ 588 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 179), ?_⟩
  have h := M_ok (n - 179) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 179 ≤ n → n + 179 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 179 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 179 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (179 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4561530
