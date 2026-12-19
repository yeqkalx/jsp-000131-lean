import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 7, 10}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 7, 10}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `423` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·61 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36710

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 7, 10}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 61

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (7, 1), (3, 2), (10, 1),
   (3, 3), (6, 2), (7, 2), (3, 4), (10, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (7, 1), (3, 2), (10, 1),
   (3, 3), (6, 2), (7, 2), (3, 4), (10, 2),
   (6, 3), (3, 5), (7, 3), (3, 6), (10, 3),
   (6, 4), (3, 7), (7, 4), (3, 8), (6, 5),
   (10, 4), (7, 5), (3, 9), (6, 6), (3, 10),
   (10, 5), (7, 6), (3, 11), (6, 7), (3, 12),
   (7, 7), (10, 6), (3, 13), (6, 8), (3, 14),
   (7, 8), (10, 7), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 483 + 61 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     79, 63, 96, 91, 93, 97, 139, 94, 98, 100, 95, 99,
     101, 143, 105, 102, 155, 106, 103, 116, 107, 109, 117, 159,
     110, 118, 258, 111, 119, 259, 123, 125, 180, 171, 126, 181,
     201, 127, 182, 202, 175, 183, 203, 187, 189, 271, 206, 190,
     283, 207, 191, 224, 219, 221, 225, 287, 222, 226, 228, 223,
     227, 229, 298, 233]
  , [     230, 299, 234, 231, 244, 235, 237, 245, 303, 238, 246, 315,
     239, 247, 334, 251, 253, 335, 319, 254, 347, 349, 255, 395,
     350, 354, 356, 351, 355, 357, 399, 361, 358, 411, 362, 359,
     372, 363, 365, 373, 415, 366, 374, 606, 367, 375, 607, 379,
     381, 436, 427, 382, 437, 457, 383, 438, 458, 431, 439, 459,
     443, 445, 770, 462]
  , [     446, 771, 463, 447, 480, 475, 477, 481, 713, 478, 482, 484,
     479, 483, 485, 699, 489, 486, 718, 490, 487, 500, 491, 493,
     501, 733, 494, 502, 734, 495, 503, 735, 507, 509, 810, 745,
     510, 811, 746, 511, 756, 747, 749, 757, 815, 750, 758, 827,
     751, 759, 846, 763, 765, 847, 831, 766, 859, 861, 767, 907,
     862, 866, 868, 863]
  , [     867, 869, 911, 873, 870, 923, 874, 871, 884, 875, 877, 885,
     927, 878, 886, 1071, 879, 887, 1083, 891, 893, 948, 939, 894,
     949, 969, 895, 950, 970, 943, 951, 971, 955, 957, 1119, 974,
     958, 1167, 975, 959, 992, 987, 989, 993, 1131, 990, 994, 996,
     991, 995, 997, 1135, 1001, 998, 1147, 1002, 999, 1012, 1003, 1005,
     1013, 1151, 1006, 1014]
  , [     1199, 1007, 1015, 1211, 1019, 1021, 1230, 1214, 1022, 1231, 1215, 1023,
     1243, 1245, 1249, 1311, 1246, 1250, 1252, 1247, 1251, 1253, 1322, 1257,
     1254, 1323, 1258, 1255, 1268, 1259, 1261, 1269, 1327, 1262, 1270, 1339,
     1263, 1271, 1358, 1275, 1277, 1359, 1343, 1278, 1371, 1373, 1279, 1419,
     1374, 1378, 1380, 1375, 1379, 1381, 1423, 1385, 1382, 1435, 1386, 1383,
     1396, 1387, 1389, 1397]
  , [     1439, 1390, 1398, 1630, 1391, 1399, 1631, 1403, 1405, 1460, 1451, 1406,
     1461, 1481, 1407, 1462, 1482, 1455, 1463, 1483, 1467, 1469, 1794, 1486,
     1470, 1795, 1487, 1471, 1504, 1499, 1501, 1505, 1737, 1502, 1506, 1508,
     1503, 1507, 1509, 1723, 1513, 1510, 1742, 1514, 1511, 1524, 1515, 1517,
     1525, 1757, 1518, 1526, 1758, 1519, 1527, 1759, 1531, 1533, 1834, 1769,
     1534, 1835, 1770, 1535]
  , [     1780, 1771, 1773, 1781, 1839, 1774, 1782, 1851, 1775, 1783, 1870, 1787,
     1789, 1871, 1855, 1790, 1883, 1885, 1791, 1931, 1886, 1890, 1892, 1887,
     1891, 1893, 1935, 1897, 1894, 1947, 1898, 1895, 1908, 1899, 1901, 1909,
     1951, 1902, 1910]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 423,
    maskSum lsU (getMask i) = i + 61 := by decide

theorem M_ok : ∀ i ∈ Finset.range 423,
    maskSum lsU (getMask i) = i + 61 := by
  intro i hi
  have hi' : i < 423 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 61 ≤ n → n ≤ 483 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 61), ?_⟩
  have h := M_ok (n - 61) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 61 ≤ n → n + 61 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 61 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 61 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (61 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36710
