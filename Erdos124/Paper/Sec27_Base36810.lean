import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 8, 10}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 8, 10}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `423` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·69 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36810

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 8, 10}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 69

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (8, 1), (3, 2), (10, 1),
   (3, 3), (6, 2), (8, 2), (3, 4), (10, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (8, 1), (3, 2), (10, 1),
   (3, 3), (6, 2), (8, 2), (3, 4), (10, 2),
   (6, 3), (3, 5), (8, 3), (3, 6), (10, 3),
   (6, 4), (3, 7), (8, 4), (3, 8), (6, 5),
   (10, 4), (3, 9), (8, 5), (6, 6), (3, 10),
   (10, 5), (3, 11), (8, 6), (6, 7), (3, 12),
   (10, 6), (3, 13), (6, 8), (8, 7), (3, 14),
   (10, 7), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 491 + 69 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     94, 130, 100, 95, 112, 101, 105, 113, 102, 106, 114, 103,
     107, 115, 109, 117, 121, 110, 118, 122, 111, 119, 123, 155,
     125, 157, 262, 126, 158, 263, 127, 159, 176, 165, 169, 177,
     166, 170, 178, 167, 171, 179, 173, 181, 185, 174, 182, 186,
     175, 183, 187, 205, 189, 217, 206, 190, 218, 207, 191, 219,
     309, 221, 302, 310]
  , [     222, 303, 228, 223, 240, 229, 233, 241, 230, 234, 242, 231,
     235, 243, 237, 245, 249, 238, 246, 250, 239, 247, 251, 361,
     253, 358, 362, 254, 359, 363, 255, 365, 373, 377, 366, 374,
     378, 367, 375, 379, 411, 381, 413, 625, 382, 414, 626, 383,
     415, 432, 421, 425, 433, 422, 426, 434, 423, 427, 435, 429,
     437, 441, 430, 438]
  , [     442, 431, 439, 443, 461, 445, 473, 462, 446, 474, 463, 447,
     475, 691, 477, 693, 697, 478, 694, 484, 479, 496, 485, 489,
     497, 486, 490, 498, 487, 491, 499, 493, 501, 505, 494, 502,
     506, 495, 503, 507, 752, 509, 745, 753, 510, 746, 754, 511,
     747, 755, 749, 757, 761, 750, 758, 762, 751, 759, 763, 873,
     765, 870, 874, 766]
  , [     871, 875, 767, 877, 885, 889, 878, 886, 890, 879, 887, 891,
     923, 893, 925, 1086, 894, 926, 1087, 895, 927, 944, 933, 937,
     945, 934, 938, 946, 935, 939, 947, 941, 949, 953, 942, 950,
     954, 943, 951, 955, 973, 957, 985, 974, 958, 986, 975, 959,
     987, 1181, 989, 1150, 1182, 990, 1151, 996, 991, 1008, 997, 1001,
     1009, 998, 1002, 1010]
  , [     999, 1003, 1011, 1005, 1013, 1017, 1006, 1014, 1018, 1007, 1015, 1019,
     1213, 1021, 1230, 1214, 1022, 1231, 1215, 1023, 1333, 1245, 1326, 1334,
     1246, 1327, 1252, 1247, 1264, 1253, 1257, 1265, 1254, 1258, 1266, 1255,
     1259, 1267, 1261, 1269, 1273, 1262, 1270, 1274, 1263, 1271, 1275, 1385,
     1277, 1382, 1386, 1278, 1383, 1387, 1279, 1389, 1397, 1401, 1390, 1398,
     1402, 1391, 1399, 1403]
  , [     1435, 1405, 1437, 1649, 1406, 1438, 1650, 1407, 1439, 1456, 1445, 1449,
     1457, 1446, 1450, 1458, 1447, 1451, 1459, 1453, 1461, 1465, 1454, 1462,
     1466, 1455, 1463, 1467, 1485, 1469, 1497, 1486, 1470, 1498, 1487, 1471,
     1499, 1715, 1501, 1717, 1721, 1502, 1718, 1508, 1503, 1520, 1509, 1513,
     1521, 1510, 1514, 1522, 1511, 1515, 1523, 1517, 1525, 1529, 1518, 1526,
     1530, 1519, 1527, 1531]
  , [     1776, 1533, 1769, 1777, 1534, 1770, 1778, 1535, 1771, 1779, 1773, 1781,
     1785, 1774, 1782, 1786, 1775, 1783, 1787, 1897, 1789, 1894, 1898, 1790,
     1895, 1899, 1791, 1901, 1909, 1913, 1902, 1910, 1914, 1903, 1911, 1915,
     1947, 1917, 1949]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 423,
    maskSum lsU (getMask i) = i + 69 := by decide

theorem M_ok : ∀ i ∈ Finset.range 423,
    maskSum lsU (getMask i) = i + 69 := by
  intro i hi
  have hi' : i < 423 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 69 ≤ n → n ≤ 491 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 69), ?_⟩
  have h := M_ok (n - 69) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 69 ≤ n → n + 69 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 69 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 69 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (69 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36810
