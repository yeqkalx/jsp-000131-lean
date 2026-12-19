import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 7, 8, 15, 16, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 7, 8, 15, 16, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `448` entries for the `11` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·19 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base478151617

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 7, 8, 15, 16, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 19

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (8, 1), (15, 1), (4, 2),
   (16, 1), (17, 1), (7, 2), (4, 3), (8, 2),
   (15, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (8, 1), (15, 1), (4, 2),
   (16, 1), (17, 1), (7, 2), (4, 3), (8, 2),
   (15, 2), (4, 4), (16, 2), (17, 2), (7, 3),
   (8, 3), (4, 5), (7, 4), (15, 3), (4, 6),
   (8, 4), (16, 3), (17, 3), (4, 7), (7, 5),
   (8, 5), (15, 4), (4, 8), (16, 4), (17, 4),
   (7, 6), (4, 9), (8, 6), (15, 5), (7, 7),
   (4, 10), (16, 5), (17, 5), (8, 7), (4, 11),
   (7, 8), (15, 6)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 466 + 19 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     7, 17, 65, 10, 12, 20, 68, 11, 13, 21, 69, 14,
     22, 48, 80, 15, 23, 49, 81, 26, 28, 52, 84, 27,
     29, 53, 85, 30, 54, 86, 112, 31, 55, 87, 113, 58,
     60, 92, 116, 59, 61, 93, 117, 62, 94, 118, 144, 63,
     95, 119, 145, 193, 122, 124, 148, 196, 123, 125, 149, 197,
     126, 150, 176, 208]
  , [     127, 151, 177, 209, 154, 156, 180, 212, 155, 157, 181, 213,
     158, 182, 214, 240, 159, 183, 215, 241, 186, 188, 220, 244,
     187, 189, 221, 245, 190, 222, 246, 287, 191, 223, 247, 314,
     316, 250, 252, 315, 317, 251, 253, 318, 350, 254, 400, 319,
     351, 255, 401, 449, 378, 380, 404, 452, 379, 381, 405, 453,
     382, 406, 432, 464]
  , [     383, 407, 433, 465, 410, 412, 436, 468, 411, 413, 437, 469,
     414, 438, 470, 496, 415, 439, 471, 497, 442, 444, 476, 500,
     443, 445, 477, 501, 446, 478, 502, 799, 447, 479, 503, 826,
     828, 506, 508, 827, 829, 507, 509, 830, 862, 510, 912, 831,
     863, 511, 913, 961, 890, 892, 916, 964, 891, 893, 917, 965,
     894, 918, 944, 976]
  , [     895, 919, 945, 977, 922, 924, 948, 980, 923, 925, 949, 981,
     926, 950, 982, 1008, 927, 951, 983, 1009, 954, 956, 988, 1012,
     955, 957, 989, 1013, 958, 990, 1014, 1088, 959, 991, 1015, 1089,
     1034, 1018, 1020, 1092, 1035, 1019, 1021, 1093, 1038, 1022, 1072, 1104,
     1039, 1023, 1073, 1105, 1050, 1052, 1076, 1108, 1051, 1053, 1077, 1109,
     1054, 1078, 1110, 1136]
  , [     1055, 1079, 1111, 1137, 1082, 1084, 1116, 1140, 1083, 1085, 1117, 1141,
     1086, 1118, 1142, 1168, 1087, 1119, 1143, 1169, 1217, 1146, 1148, 1172,
     1220, 1147, 1149, 1173, 1221, 1150, 1174, 1200, 1232, 1151, 1175, 1201,
     1233, 1178, 1180, 1204, 1236, 1179, 1181, 1205, 1237, 1182, 1206, 1238,
     1264, 1183, 1207, 1239, 1265, 1210, 1212, 1244, 1268, 1211, 1213, 1245,
     1269, 1214, 1246, 1270]
  , [     1311, 1215, 1247, 1271, 1338, 1340, 1274, 1276, 1339, 1341, 1275, 1277,
     1342, 1374, 1278, 1424, 1343, 1375, 1279, 1425, 1473, 1402, 1404, 1428,
     1476, 1403, 1405, 1429, 1477, 1406, 1430, 1456, 1488, 1407, 1431, 1457,
     1489, 1434, 1436, 1460, 1492, 1435, 1437, 1461, 1493, 1438, 1462, 1494,
     1520, 1439, 1463, 1495, 1521, 1466, 1468, 1500, 1524, 1467, 1469, 1501,
     1525, 1470, 1502, 1526]
  , [     1823, 1471, 1503, 1527, 1850, 1852, 1530, 1532, 1851, 1853, 1531, 1533,
     1854, 1886, 1534, 1936, 1855, 1887, 1535, 1937, 1985, 1914, 1916, 1940,
     1988, 1915, 1917, 1941, 1989, 1918, 1942, 1968, 2000, 1919, 1943, 1969,
     2001, 1946, 1948, 1972, 2004, 1947, 1949, 1973, 2005, 1950, 1974, 2006,
     2032, 1951, 1975, 2007, 2033, 1978, 1980, 2012, 2036, 1979, 1981, 2013,
     2037, 1982, 2014, 2038]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 448,
    maskSum lsU (getMask i) = i + 19 := by decide

theorem M_ok : ∀ i ∈ Finset.range 448,
    maskSum lsU (getMask i) = i + 19 := by
  intro i hi
  have hi' : i < 448 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 19 ≤ n → n ≤ 466 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 19), ?_⟩
  have h := M_ok (n - 19) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 19 ≤ n → n + 19 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 19 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 19 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (19 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base478151617
