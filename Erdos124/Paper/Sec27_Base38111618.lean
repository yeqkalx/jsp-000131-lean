import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 11, 16, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 11, 16, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `442` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·80 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38111618

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 11, 16, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 80

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (16, 1),
   (18, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (16, 1),
   (18, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (3, 5), (16, 2), (18, 2), (8, 3), (3, 6),
   (11, 3), (3, 7), (8, 4), (16, 3), (18, 3),
   (3, 8), (11, 4), (3, 9), (8, 5), (3, 10),
   (16, 4), (18, 4), (11, 5), (3, 11), (8, 6),
   (3, 12), (16, 5), (3, 13), (11, 6), (18, 5),
   (8, 7), (3, 14), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 521 + 80 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     122, 119, 160, 123, 125, 161, 139, 141, 146, 126, 162, 147,
     127, 163, 153, 143, 169, 150, 176, 154, 151, 170, 155, 157,
     171, 173, 178, 180, 158, 179, 174, 159, 185, 175, 205, 182,
     212, 186, 183, 206, 187, 189, 207, 233, 214, 240, 190, 215,
     234, 191, 221, 235, 237, 242, 244, 222, 243, 238, 223, 249,
     239, 342, 246, 318]
  , [     250, 247, 319, 251, 253, 365, 370, 372, 350, 254, 366, 351,
     255, 367, 554, 374, 541, 378, 375, 416, 379, 381, 417, 395,
     397, 402, 382, 418, 403, 383, 419, 409, 399, 425, 406, 432,
     410, 407, 426, 411, 413, 427, 429, 434, 436, 414, 435, 430,
     415, 441, 431, 461, 438, 468, 442, 439, 462, 443, 445, 463,
     489, 470, 496, 446]
  , [     471, 490, 447, 477, 491, 493, 498, 500, 478, 499, 494, 479,
     505, 495, 682, 502, 669, 506, 503, 690, 507, 509, 691, 686,
     671, 697, 510, 717, 694, 511, 698, 695, 718, 699, 701, 719,
     745, 726, 752, 702, 727, 746, 703, 733, 747, 749, 754, 756,
     734, 755, 750, 735, 761, 751, 854, 758, 830, 762, 759, 831,
     763, 765, 877, 882]
  , [     884, 862, 766, 878, 863, 767, 879, 1047, 886, 1051, 890, 887,
     928, 891, 893, 929, 907, 909, 914, 894, 930, 915, 895, 931,
     921, 911, 937, 918, 944, 922, 919, 938, 923, 925, 939, 941,
     946, 948, 926, 947, 942, 927, 953, 943, 973, 950, 980, 954,
     951, 974, 955, 957, 975, 1001, 982, 1008, 958, 983, 1002, 959,
     989, 1003, 1005, 1010]
  , [     1012, 990, 1011, 1006, 991, 1017, 1007, 1175, 1014, 1179, 1018, 1015,
     1197, 1019, 1021, 1182, 1203, 1198, 1183, 1022, 1199, 1229, 1023, 1236,
     1210, 1207, 1230, 1211, 1213, 1231, 1257, 1238, 1264, 1214, 1239, 1258,
     1215, 1245, 1259, 1261, 1266, 1268, 1246, 1267, 1262, 1247, 1273, 1263,
     1366, 1270, 1342, 1274, 1271, 1343, 1275, 1277, 1389, 1394, 1396, 1374,
     1278, 1390, 1375, 1279]
  , [     1391, 1578, 1398, 1565, 1402, 1399, 1440, 1403, 1405, 1441, 1419, 1421,
     1426, 1406, 1442, 1427, 1407, 1443, 1433, 1423, 1449, 1430, 1456, 1434,
     1431, 1450, 1435, 1437, 1451, 1453, 1458, 1460, 1438, 1459, 1454, 1439,
     1465, 1455, 1485, 1462, 1492, 1466, 1463, 1486, 1467, 1469, 1487, 1513,
     1494, 1520, 1470, 1495, 1514, 1471, 1501, 1515, 1517, 1522, 1524, 1502,
     1523, 1518, 1503, 1529]
  , [     1519, 1706, 1526, 1693, 1530, 1527, 1714, 1531, 1533, 1715, 1710, 1695,
     1721, 1534, 1741, 1718, 1535, 1722, 1719, 1742, 1723, 1725, 1743, 1769,
     1750, 1776, 1726, 1751, 1770, 1727, 1757, 1771, 1773, 1778, 1780, 1758,
     1779, 1774, 1759, 1785, 1775, 1878, 1782, 1854, 1786, 1783, 1855, 1787,
     1789, 1901, 1906, 1908, 1886, 1790, 1902, 1887, 1791, 1903]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 442,
    maskSum lsU (getMask i) = i + 80 := by decide

theorem M_ok : ∀ i ∈ Finset.range 442,
    maskSum lsU (getMask i) = i + 80 := by
  intro i hi
  have hi' : i < 442 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 80 ≤ n → n ≤ 521 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 80), ?_⟩
  have h := M_ok (n - 80) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 80 ≤ n → n + 80 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 80 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 80 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (80 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38111618
