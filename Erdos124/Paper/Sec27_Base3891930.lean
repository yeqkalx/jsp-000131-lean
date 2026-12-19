import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 9, 19, 30}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 9, 19, 30}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `413` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·81 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3891930

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 9, 19, 30}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 81

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (19, 1),
   (3, 3), (30, 1), (8, 2), (3, 4), (9, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (19, 1),
   (3, 3), (30, 1), (8, 2), (3, 4), (9, 2),
   (3, 5), (19, 2), (8, 3), (3, 6), (9, 3),
   (30, 2), (3, 7), (8, 4), (3, 8), (9, 4),
   (19, 3), (3, 9), (30, 3), (8, 5), (3, 10),
   (9, 5), (19, 4), (3, 11), (8, 6), (3, 12),
   (9, 6), (30, 4), (3, 13), (8, 7), (19, 5),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 493 + 81 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     134, 140, 110, 114, 116, 111, 115, 117, 258, 142, 146, 148,
     118, 124, 149, 119, 125, 262, 162, 150, 156, 126, 151, 157,
     127, 197, 270, 166, 158, 176, 167, 159, 177, 199, 205, 209,
     174, 178, 180, 175, 179, 181, 207, 211, 213, 286, 182, 188,
     226, 183, 189, 227, 215, 221, 306, 190, 303, 230, 191, 240,
     231, 223, 241, 310]
  , [     316, 354, 238, 242, 244, 239, 243, 245, 318, 388, 358, 319,
     246, 252, 351, 247, 253, 390, 396, 366, 370, 254, 367, 371,
     255, 770, 398, 402, 404, 374, 380, 405, 375, 381, 774, 418,
     406, 412, 382, 407, 413, 383, 453, 782, 422, 414, 432, 423,
     415, 433, 455, 461, 465, 430, 434, 436, 431, 435, 437, 463,
     467, 469, 798, 438]
  , [     444, 482, 439, 445, 483, 471, 477, 818, 446, 815, 486, 447,
     496, 487, 479, 497, 822, 828, 866, 494, 498, 500, 495, 499,
     501, 830, 900, 870, 831, 502, 508, 863, 503, 509, 902, 908,
     878, 882, 510, 879, 883, 511, 1026, 910, 914, 916, 886, 892,
     917, 887, 893, 1030, 930, 918, 924, 894, 919, 925, 895, 965,
     1038, 934, 926, 944]
  , [     935, 927, 945, 967, 973, 977, 942, 946, 948, 943, 947, 949,
     975, 979, 981, 1054, 950, 956, 994, 951, 957, 995, 983, 989,
     1074, 958, 1071, 998, 959, 1008, 999, 991, 1009, 1078, 1084, 1122,
     1006, 1010, 1012, 1007, 1011, 1013, 1086, 1156, 1126, 1087, 1014, 1020,
     1119, 1015, 1021, 1158, 1164, 1134, 1138, 1022, 1135, 1139, 1023, 1282,
     1166, 1170, 1172, 1142]
  , [     1148, 1173, 1143, 1149, 1286, 1186, 1174, 1180, 1150, 1175, 1181, 1151,
     1221, 1294, 1190, 1182, 1200, 1191, 1183, 1201, 1223, 1229, 1233, 1198,
     1202, 1204, 1199, 1203, 1205, 1231, 1235, 1237, 1310, 1206, 1212, 1250,
     1207, 1213, 1251, 1239, 1245, 1330, 1214, 1327, 1254, 1215, 1264, 1255,
     1247, 1265, 1334, 1340, 1378, 1262, 1266, 1268, 1263, 1267, 1269, 1342,
     1412, 1382, 1343, 1270]
  , [     1276, 1375, 1271, 1277, 1414, 1420, 1390, 1394, 1278, 1391, 1395, 1279,
     1794, 1422, 1426, 1428, 1398, 1404, 1429, 1399, 1405, 1798, 1442, 1430,
     1436, 1406, 1431, 1437, 1407, 1477, 1806, 1446, 1438, 1456, 1447, 1439,
     1457, 1479, 1485, 1489, 1454, 1458, 1460, 1455, 1459, 1461, 1487, 1491,
     1493, 1822, 1462, 1468, 1506, 1463, 1469, 1507, 1495, 1501, 1842, 1470,
     1839, 1510, 1471, 1520]
  , [     1511, 1503, 1521, 1846, 1852, 1890, 1518, 1522, 1524, 1519, 1523, 1525,
     1854, 1924, 1894, 1855, 1526, 1532, 1887, 1527, 1533, 1926, 1932, 1902,
     1906, 1534, 1903, 1907, 1535]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 413,
    maskSum lsU (getMask i) = i + 81 := by decide

theorem M_ok : ∀ i ∈ Finset.range 413,
    maskSum lsU (getMask i) = i + 81 := by
  intro i hi
  have hi' : i < 413 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 81 ≤ n → n ≤ 493 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 81), ?_⟩
  have h := M_ok (n - 81) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 81 ≤ n → n + 81 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 81 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 81 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (81 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3891930
