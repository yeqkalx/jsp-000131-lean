import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 23, 27}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 23, 27}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `464` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·48 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3792327

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 23, 27}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 48

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (23, 1),
   (3, 3), (27, 1), (7, 2), (3, 4), (9, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (23, 1),
   (3, 3), (27, 1), (7, 2), (3, 4), (9, 2),
   (3, 5), (7, 3), (23, 2), (3, 6), (9, 3),
   (27, 2), (3, 7), (7, 4), (3, 8), (9, 4),
   (23, 3), (7, 5), (3, 9), (27, 3), (3, 10),
   (9, 5), (7, 6), (3, 11), (23, 4), (3, 12),
   (9, 6), (27, 4), (7, 7), (3, 13), (3, 14),
   (9, 7), (7, 8), (23, 5), (3, 15), (27, 5)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 511 + 48 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     30, 128, 48, 31, 46, 49, 96, 47, 130, 50, 132, 52,
     51, 98, 53, 100, 99, 134, 54, 140, 60, 55, 102, 61,
     108, 103, 142, 62, 160, 112, 63, 110, 113, 148, 111, 162,
     114, 164, 116, 115, 150, 117, 156, 151, 166, 118, 172, 124,
     119, 158, 125, 176, 159, 174, 126, 224, 175, 127, 178, 273,
     180, 179, 226, 181]
  , [     228, 227, 275, 182, 277, 188, 183, 230, 189, 236, 231, 279,
     190, 285, 240, 191, 238, 241, 384, 239, 287, 242, 305, 244,
     243, 386, 245, 388, 308, 307, 246, 309, 252, 247, 390, 253,
     396, 316, 311, 254, 317, 364, 255, 398, 318, 416, 368, 319,
     366, 369, 404, 367, 418, 370, 420, 372, 371, 406, 373, 412,
     407, 422, 374, 428]
  , [     380, 375, 414, 381, 432, 415, 430, 382, 480, 431, 383, 434,
     785, 436, 435, 482, 437, 484, 483, 787, 438, 789, 444, 439,
     486, 445, 492, 487, 791, 446, 797, 496, 447, 494, 497, 896,
     495, 799, 498, 817, 500, 499, 898, 501, 900, 820, 819, 502,
     821, 508, 503, 902, 509, 908, 828, 823, 510, 829, 876, 511,
     910, 830, 928, 880]
  , [     831, 878, 881, 916, 879, 930, 882, 932, 884, 883, 918, 885,
     924, 919, 934, 886, 940, 892, 887, 926, 893, 944, 927, 942,
     894, 992, 943, 895, 946, 1041, 948, 947, 994, 949, 996, 995,
     1043, 950, 1045, 956, 951, 998, 957, 1004, 999, 1047, 958, 1053,
     1008, 959, 1006, 1009, 1152, 1007, 1055, 1010, 1073, 1012, 1011, 1154,
     1013, 1156, 1076, 1075]
  , [     1014, 1077, 1020, 1015, 1158, 1021, 1164, 1084, 1079, 1022, 1085, 1132,
     1023, 1166, 1086, 1184, 1136, 1087, 1134, 1137, 1172, 1135, 1186, 1138,
     1188, 1140, 1139, 1174, 1141, 1180, 1175, 1190, 1142, 1196, 1148, 1143,
     1182, 1149, 1200, 1183, 1198, 1150, 1248, 1199, 1151, 1202, 1297, 1204,
     1203, 1250, 1205, 1252, 1251, 1299, 1206, 1301, 1212, 1207, 1254, 1213,
     1260, 1255, 1303, 1214]
  , [     1309, 1264, 1215, 1262, 1265, 1408, 1263, 1311, 1266, 1329, 1268, 1267,
     1410, 1269, 1412, 1332, 1331, 1270, 1333, 1276, 1271, 1414, 1277, 1420,
     1340, 1335, 1278, 1341, 1388, 1279, 1422, 1342, 1440, 1392, 1343, 1390,
     1393, 1428, 1391, 1442, 1394, 1444, 1396, 1395, 1430, 1397, 1436, 1431,
     1446, 1398, 1452, 1404, 1399, 1438, 1405, 1456, 1439, 1454, 1406, 1504,
     1455, 1407, 1458, 1809]
  , [     1460, 1459, 1506, 1461, 1508, 1507, 1811, 1462, 1813, 1468, 1463, 1510,
     1469, 1516, 1511, 1815, 1470, 1821, 1520, 1471, 1518, 1521, 1920, 1519,
     1823, 1522, 1841, 1524, 1523, 1922, 1525, 1924, 1844, 1843, 1526, 1845,
     1532, 1527, 1926, 1533, 1932, 1852, 1847, 1534, 1853, 1900, 1535, 1934,
     1854, 1952, 1904, 1855, 1902, 1905, 1940, 1903, 1954, 1906, 1956, 1908,
     1907, 1942, 1909, 1948]
  , [     1943, 1958, 1910, 1964, 1916, 1911, 1950, 1917, 1968, 1951, 1966, 1918,
     2016, 1967, 1919, 1970]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 464,
    maskSum lsU (getMask i) = i + 48 := by decide

theorem M_ok : ∀ i ∈ Finset.range 464,
    maskSum lsU (getMask i) = i + 48 := by
  intro i hi
  have hi' : i < 464 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 48 ≤ n → n ≤ 511 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 48), ?_⟩
  have h := M_ok (n - 48) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 48 ≤ n → n + 48 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 48 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 48 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (48 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3792327
