import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 8, 9}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 8, 9}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `456` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·63 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3789

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 8, 9}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 63

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (8, 1), (3, 2), (9, 1),
   (3, 3), (7, 2), (8, 2), (3, 4), (9, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (8, 1), (3, 2), (9, 1),
   (3, 3), (7, 2), (8, 2), (3, 4), (9, 2),
   (3, 5), (7, 3), (8, 3), (3, 6), (9, 3),
   (3, 7), (7, 4), (8, 4), (3, 8), (9, 4),
   (7, 5), (3, 9), (8, 5), (3, 10), (9, 5),
   (7, 6), (3, 11), (8, 6), (3, 12), (9, 6),
   (7, 7), (3, 13), (8, 7), (3, 14), (9, 7),
   (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 518 + 63 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     63, 70, 74, 76, 71, 75, 77, 89, 130, 132, 78, 90,
     92, 79, 91, 93, 97, 138, 140, 94, 98, 100, 95, 99,
     101, 105, 154, 156, 102, 106, 108, 103, 107, 109, 121, 162,
     164, 110, 122, 124, 111, 123, 125, 166, 170, 172, 126, 171,
     173, 127, 192, 286, 174, 186, 188, 175, 187, 189, 196, 200,
     195, 190, 201, 295]
  , [     191, 198, 202, 204, 199, 203, 205, 217, 303, 315, 206, 218,
     220, 207, 219, 221, 225, 319, 326, 222, 226, 228, 223, 227,
     229, 233, 388, 334, 230, 234, 236, 231, 235, 237, 249, 396,
     350, 238, 250, 252, 239, 251, 253, 410, 412, 358, 254, 364,
     359, 255, 365, 377, 418, 420, 366, 378, 380, 367, 379, 381,
     422, 426, 428, 382]
  , [     427, 429, 383, 448, 798, 430, 442, 444, 431, 443, 445, 452,
     456, 451, 446, 457, 807, 447, 454, 458, 460, 455, 459, 461,
     473, 815, 827, 462, 474, 476, 463, 475, 477, 481, 831, 838,
     478, 482, 484, 479, 483, 485, 489, 900, 846, 486, 490, 492,
     487, 491, 493, 505, 908, 862, 494, 506, 508, 495, 507, 509,
     922, 924, 870, 510]
  , [     876, 871, 511, 877, 889, 930, 932, 878, 890, 892, 879, 891,
     893, 934, 938, 940, 894, 939, 941, 895, 960, 1054, 942, 954,
     956, 943, 955, 957, 964, 968, 963, 958, 969, 1063, 959, 966,
     970, 972, 967, 971, 973, 985, 1071, 1083, 974, 986, 988, 975,
     987, 989, 993, 1087, 1094, 990, 994, 996, 991, 995, 997, 1001,
     1156, 1102, 998, 1002]
  , [     1004, 999, 1003, 1005, 1017, 1164, 1118, 1006, 1018, 1020, 1007, 1019,
     1021, 1178, 1180, 1126, 1022, 1132, 1127, 1023, 1133, 1145, 1186, 1188,
     1134, 1146, 1148, 1135, 1147, 1149, 1190, 1194, 1196, 1150, 1195, 1197,
     1151, 1216, 1310, 1198, 1210, 1212, 1199, 1211, 1213, 1220, 1224, 1219,
     1214, 1225, 1319, 1215, 1222, 1226, 1228, 1223, 1227, 1229, 1241, 1327,
     1339, 1230, 1242, 1244]
  , [     1231, 1243, 1245, 1249, 1343, 1350, 1246, 1250, 1252, 1247, 1251, 1253,
     1257, 1412, 1358, 1254, 1258, 1260, 1255, 1259, 1261, 1273, 1420, 1374,
     1262, 1274, 1276, 1263, 1275, 1277, 1434, 1436, 1382, 1278, 1388, 1383,
     1279, 1389, 1401, 1442, 1444, 1390, 1402, 1404, 1391, 1403, 1405, 1446,
     1450, 1452, 1406, 1451, 1453, 1407, 1472, 1822, 1454, 1466, 1468, 1455,
     1467, 1469, 1476, 1480]
  , [     1475, 1470, 1481, 1831, 1471, 1478, 1482, 1484, 1479, 1483, 1485, 1497,
     1839, 1851, 1486, 1498, 1500, 1487, 1499, 1501, 1505, 1855, 1862, 1502,
     1506, 1508, 1503, 1507, 1509, 1513, 1924, 1870, 1510, 1514, 1516, 1511,
     1515, 1517, 1529, 1932, 1886, 1518, 1530, 1532, 1519, 1531, 1533, 1946,
     1948, 1894, 1534, 1900, 1895, 1535, 1901, 1913, 1954, 1956, 1902, 1914,
     1916, 1903, 1915, 1917]
  , [     1958, 1962, 1964, 1918, 1963, 1965, 1919, 1984]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 456,
    maskSum lsU (getMask i) = i + 63 := by decide

theorem M_ok : ∀ i ∈ Finset.range 456,
    maskSum lsU (getMask i) = i + 63 := by
  intro i hi
  have hi' : i < 456 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 63 ≤ n → n ≤ 518 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 63), ?_⟩
  have h := M_ok (n - 63) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 63 ≤ n → n + 63 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 63 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 63 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (63 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3789
