import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 11, 16, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 11, 16, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `407` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·106 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39111617

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 11, 16, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 106

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (16, 1),
   (17, 1), (3, 3), (3, 4), (9, 2), (11, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (16, 1),
   (17, 1), (3, 3), (3, 4), (9, 2), (11, 2),
   (3, 5), (16, 2), (17, 2), (3, 6), (9, 3),
   (11, 3), (3, 7), (16, 3), (17, 3), (3, 8),
   (9, 4), (11, 4), (3, 9), (3, 10), (9, 5),
   (16, 4), (17, 4), (11, 5), (3, 11), (3, 12),
   (9, 6), (16, 5), (17, 5), (3, 13), (11, 6),
   (3, 14), (9, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 512 + 106 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     146, 162, 152, 147, 142, 153, 169, 143, 176, 150, 166, 154,
     151, 167, 155, 171, 201, 178, 208, 184, 158, 174, 185, 159,
     175, 203, 182, 210, 186, 183, 211, 187, 217, 233, 207, 240,
     214, 190, 218, 215, 191, 219, 235, 531, 242, 537, 248, 222,
     238, 249, 223, 239, 535, 246, 539, 250, 247, 562, 251, 385,
     542, 558, 569, 543]
  , [     254, 386, 566, 255, 387, 567, 393, 571, 400, 416, 390, 401,
     394, 391, 602, 395, 575, 402, 418, 408, 403, 398, 409, 425,
     399, 432, 406, 422, 410, 407, 423, 411, 427, 457, 434, 464,
     440, 414, 430, 441, 415, 431, 459, 438, 466, 442, 439, 467,
     443, 473, 489, 463, 496, 470, 446, 474, 471, 447, 475, 491,
     659, 498, 665, 504]
  , [     478, 494, 505, 479, 495, 663, 502, 667, 506, 503, 690, 507,
     696, 670, 686, 697, 671, 510, 715, 694, 511, 698, 695, 723,
     699, 729, 745, 719, 752, 726, 702, 730, 727, 703, 731, 747,
     1048, 754, 1038, 760, 734, 750, 761, 735, 751, 1050, 758, 1063,
     762, 759, 1097, 763, 897, 1080, 1054, 1070, 1081, 766, 898, 1099,
     767, 899, 1082, 905]
  , [     1107, 912, 928, 902, 913, 906, 903, 1086, 907, 1111, 914, 930,
     920, 915, 910, 921, 937, 911, 944, 918, 934, 922, 919, 935,
     923, 939, 969, 946, 976, 952, 926, 942, 953, 927, 943, 971,
     950, 978, 954, 951, 979, 955, 985, 1001, 975, 1008, 982, 958,
     986, 983, 959, 987, 1003, 1176, 1010, 1166, 1016, 990, 1006, 1017,
     991, 1007, 1178, 1014]
  , [     1191, 1018, 1015, 1225, 1019, 1232, 1208, 1182, 1198, 1209, 1022, 1199,
     1227, 1023, 1234, 1210, 1207, 1235, 1211, 1241, 1257, 1231, 1264, 1238,
     1214, 1242, 1239, 1215, 1243, 1259, 1555, 1266, 1561, 1272, 1246, 1262,
     1273, 1247, 1263, 1559, 1270, 1563, 1274, 1271, 1586, 1275, 1409, 1566,
     1582, 1593, 1567, 1278, 1410, 1590, 1279, 1411, 1591, 1417, 1595, 1424,
     1440, 1414, 1425, 1418]
  , [     1415, 1626, 1419, 1599, 1426, 1442, 1432, 1427, 1422, 1433, 1449, 1423,
     1456, 1430, 1446, 1434, 1431, 1447, 1435, 1451, 1481, 1458, 1488, 1464,
     1438, 1454, 1465, 1439, 1455, 1483, 1462, 1490, 1466, 1463, 1491, 1467,
     1497, 1513, 1487, 1520, 1494, 1470, 1498, 1495, 1471, 1499, 1515, 1683,
     1522, 1689, 1528, 1502, 1518, 1529, 1503, 1519, 1687, 1526, 1691, 1530,
     1527, 1714, 1531, 1720]
  , [     1694, 1710, 1721, 1695, 1534, 1739, 1718, 1535, 1722, 1719, 1747, 1723,
     1753, 1769, 1743, 1776, 1750, 1726, 1754, 1751, 1727, 1755, 1771]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 407,
    maskSum lsU (getMask i) = i + 106 := by decide

theorem M_ok : ∀ i ∈ Finset.range 407,
    maskSum lsU (getMask i) = i + 106 := by
  intro i hi
  have hi' : i < 407 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 106 ≤ n → n ≤ 512 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 106), ?_⟩
  have h := M_ok (n - 106) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 106 ≤ n → n + 106 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 106 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 106 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (106 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base39111617
