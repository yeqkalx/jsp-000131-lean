import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 23, 29}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 23, 29}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `480` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·41 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3792329

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 23, 29}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 41

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (23, 1),
   (3, 3), (29, 1), (7, 2), (3, 4), (9, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (23, 1),
   (3, 3), (29, 1), (7, 2), (3, 4), (9, 2),
   (3, 5), (7, 3), (23, 2), (3, 6), (9, 3),
   (29, 2), (3, 7), (7, 4), (3, 8), (9, 4),
   (23, 3), (7, 5), (3, 9), (29, 3), (3, 10),
   (9, 5), (7, 6), (3, 11), (23, 4), (3, 12),
   (9, 6), (29, 4), (7, 7), (3, 13), (3, 14),
   (9, 7), (7, 8), (23, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 520 + 41 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     28, 23, 38, 29, 44, 39, 76, 30, 128, 48, 31, 46,
     49, 78, 47, 96, 50, 132, 52, 51, 84, 53, 98, 85,
     100, 54, 140, 60, 55, 92, 61, 102, 93, 108, 62, 160,
     94, 63, 112, 95, 110, 113, 162, 111, 164, 114, 196, 116,
     115, 156, 117, 166, 157, 172, 118, 204, 124, 119, 176, 125,
     174, 177, 206, 126]
  , [     224, 178, 127, 180, 179, 212, 181, 226, 213, 228, 182, 277,
     188, 183, 220, 189, 230, 221, 236, 190, 285, 222, 191, 240,
     223, 238, 241, 287, 239, 305, 242, 303, 244, 243, 388, 245,
     307, 340, 309, 246, 341, 252, 247, 396, 253, 311, 348, 317,
     254, 349, 364, 255, 416, 350, 319, 368, 351, 366, 369, 418,
     367, 420, 370, 452]
  , [     372, 371, 412, 373, 422, 413, 428, 374, 460, 380, 375, 432,
     381, 430, 433, 462, 382, 480, 434, 383, 436, 435, 468, 437,
     482, 469, 484, 438, 789, 444, 439, 476, 445, 486, 477, 492,
     446, 797, 478, 447, 496, 479, 494, 497, 799, 495, 817, 498,
     815, 500, 499, 900, 501, 819, 852, 821, 502, 853, 508, 503,
     908, 509, 823, 860]
  , [     829, 510, 861, 876, 511, 928, 862, 831, 880, 863, 878, 881,
     930, 879, 932, 882, 964, 884, 883, 924, 885, 934, 925, 940,
     886, 972, 892, 887, 944, 893, 942, 945, 974, 894, 992, 946,
     895, 948, 947, 980, 949, 994, 981, 996, 950, 1045, 956, 951,
     988, 957, 998, 989, 1004, 958, 1053, 990, 959, 1008, 991, 1006,
     1009, 1055, 1007, 1073]
  , [     1010, 1071, 1012, 1011, 1156, 1013, 1075, 1108, 1077, 1014, 1109, 1020,
     1015, 1164, 1021, 1079, 1116, 1085, 1022, 1117, 1132, 1023, 1184, 1118,
     1087, 1136, 1119, 1134, 1137, 1186, 1135, 1188, 1138, 1220, 1140, 1139,
     1180, 1141, 1190, 1181, 1196, 1142, 1228, 1148, 1143, 1200, 1149, 1198,
     1201, 1230, 1150, 1248, 1202, 1151, 1204, 1203, 1236, 1205, 1250, 1237,
     1252, 1206, 1301, 1212]
  , [     1207, 1244, 1213, 1254, 1245, 1260, 1214, 1309, 1246, 1215, 1264, 1247,
     1262, 1265, 1311, 1263, 1329, 1266, 1327, 1268, 1267, 1412, 1269, 1331,
     1364, 1333, 1270, 1365, 1276, 1271, 1420, 1277, 1335, 1372, 1341, 1278,
     1373, 1388, 1279, 1440, 1374, 1343, 1392, 1375, 1390, 1393, 1442, 1391,
     1444, 1394, 1476, 1396, 1395, 1436, 1397, 1446, 1437, 1452, 1398, 1484,
     1404, 1399, 1456, 1405]
  , [     1454, 1457, 1486, 1406, 1504, 1458, 1407, 1460, 1459, 1492, 1461, 1506,
     1493, 1508, 1462, 1813, 1468, 1463, 1500, 1469, 1510, 1501, 1516, 1470,
     1821, 1502, 1471, 1520, 1503, 1518, 1521, 1823, 1519, 1841, 1522, 1839,
     1524, 1523, 1924, 1525, 1843, 1876, 1845, 1526, 1877, 1532, 1527, 1932,
     1533, 1847, 1884, 1853, 1534, 1885, 1900, 1535, 1952, 1886, 1855, 1904,
     1887, 1902, 1905, 1954]
  , [     1903, 1956, 1906, 1988, 1908, 1907, 1948, 1909, 1958, 1949, 1964, 1910,
     1996, 1916, 1911, 1968, 1917, 1966, 1969, 1998, 1918, 2016, 1970, 1919,
     1972, 1971, 2004, 1973, 2018, 2005, 2020, 1974]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 480,
    maskSum lsU (getMask i) = i + 41 := by decide

theorem M_ok : ∀ i ∈ Finset.range 480,
    maskSum lsU (getMask i) = i + 41 := by
  intro i hi
  have hi' : i < 480 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 41 ≤ n → n ≤ 520 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 41), ?_⟩
  have h := M_ok (n - 41) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 41 ≤ n → n + 41 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 41 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 41 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (41 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3792329
