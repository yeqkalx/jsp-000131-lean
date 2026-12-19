import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 7, 8, 9, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 7, 8, 9, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `444` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·68 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base478921

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 7, 8, 9, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 68

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (8, 1), (9, 1), (4, 2),
   (21, 1), (7, 2), (4, 3), (8, 2), (9, 2),
   (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (8, 1), (9, 1), (4, 2),
   (21, 1), (7, 2), (4, 3), (8, 2), (9, 2),
   (4, 4), (7, 3), (21, 2), (8, 3), (9, 3),
   (4, 5), (7, 4), (4, 6), (8, 4), (9, 4),
   (21, 3), (4, 7), (7, 5), (8, 5), (9, 5),
   (4, 8), (7, 6), (21, 4), (4, 9), (8, 6),
   (9, 6), (7, 7), (4, 10), (8, 7), (21, 5),
   (4, 11), (9, 7), (7, 8)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 511 + 68 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     71, 75, 77, 130, 82, 78, 88, 131, 83, 79, 89, 104,
     86, 90, 92, 105, 87, 91, 93, 108, 142, 94, 107, 109,
     143, 95, 110, 120, 154, 115, 111, 121, 155, 118, 122, 124,
     158, 119, 123, 125, 159, 174, 126, 552, 179, 175, 127, 553,
     182, 186, 188, 556, 183, 187, 189, 557, 195, 190, 201, 568,
     198, 191, 204, 569]
  , [     199, 203, 205, 386, 210, 206, 216, 387, 211, 207, 217, 232,
     214, 218, 220, 233, 215, 219, 221, 236, 398, 222, 235, 237,
     399, 223, 238, 248, 410, 243, 239, 249, 411, 246, 250, 252,
     414, 247, 251, 253, 415, 430, 254, 622, 435, 431, 255, 623,
     438, 442, 444, 634, 439, 443, 445, 635, 451, 446, 457, 638,
     454, 447, 460, 639]
  , [     455, 459, 461, 700, 466, 462, 472, 701, 467, 463, 473, 488,
     470, 474, 476, 489, 471, 475, 477, 492, 898, 478, 491, 493,
     899, 479, 494, 504, 744, 499, 495, 505, 745, 502, 506, 508,
     748, 503, 507, 509, 749, 911, 510, 750, 760, 922, 511, 751,
     761, 923, 758, 762, 764, 926, 759, 763, 765, 927, 942, 766,
     1024, 947, 943, 767]
  , [     1025, 950, 954, 956, 1028, 951, 955, 957, 1029, 963, 958, 969,
     1034, 966, 959, 972, 1035, 967, 971, 973, 1038, 978, 974, 984,
     1039, 979, 975, 985, 1000, 982, 986, 988, 1001, 983, 987, 989,
     1004, 1067, 990, 1003, 1005, 1070, 991, 1006, 1016, 1071, 1011, 1007,
     1017, 1082, 1014, 1018, 1020, 1083, 1015, 1019, 1021, 1086, 1097, 1022,
     1094, 1087, 1100, 1023]
  , [     1095, 1099, 1101, 1154, 1106, 1102, 1112, 1155, 1107, 1103, 1113, 1128,
     1110, 1114, 1116, 1129, 1111, 1115, 1117, 1132, 1166, 1118, 1131, 1133,
     1167, 1119, 1134, 1144, 1178, 1139, 1135, 1145, 1179, 1142, 1146, 1148,
     1182, 1143, 1147, 1149, 1183, 1198, 1150, 1576, 1203, 1199, 1151, 1577,
     1206, 1210, 1212, 1580, 1207, 1211, 1213, 1581, 1219, 1214, 1225, 1592,
     1222, 1215, 1228, 1593]
  , [     1223, 1227, 1229, 1410, 1234, 1230, 1240, 1411, 1235, 1231, 1241, 1256,
     1238, 1242, 1244, 1257, 1239, 1243, 1245, 1260, 1422, 1246, 1259, 1261,
     1423, 1247, 1262, 1272, 1434, 1267, 1263, 1273, 1435, 1270, 1274, 1276,
     1438, 1271, 1275, 1277, 1439, 1454, 1278, 1646, 1459, 1455, 1279, 1647,
     1462, 1466, 1468, 1658, 1463, 1467, 1469, 1659, 1475, 1470, 1481, 1662,
     1478, 1471, 1484, 1663]
  , [     1479, 1483, 1485, 1724, 1490, 1486, 1496, 1725, 1491, 1487, 1497, 1512,
     1494, 1498, 1500, 1513, 1495, 1499, 1501, 1516, 1922, 1502, 1515, 1517,
     1923, 1503, 1518, 1528, 1768, 1523, 1519, 1529, 1769, 1526, 1530, 1532,
     1772, 1527, 1531, 1533, 1773, 1935, 1534, 1774, 1784, 1946, 1535, 1775,
     1785, 1947, 1782, 1786, 1788, 1950, 1783, 1787, 1789, 1951, 1966, 1790]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 444,
    maskSum lsU (getMask i) = i + 68 := by decide

theorem M_ok : ∀ i ∈ Finset.range 444,
    maskSum lsU (getMask i) = i + 68 := by
  intro i hi
  have hi' : i < 444 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 68 ≤ n → n ≤ 511 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 68), ?_⟩
  have h := M_ok (n - 68) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 68 ≤ n → n + 68 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 68 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 68 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (68 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base478921
