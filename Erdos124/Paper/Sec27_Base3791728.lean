import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 17, 28}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 17, 28}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `453` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·51 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791728

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 17, 28}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 51

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (17, 1),
   (3, 3), (28, 1), (7, 2), (3, 4), (9, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (17, 1),
   (3, 3), (28, 1), (7, 2), (3, 4), (9, 2),
   (3, 5), (17, 2), (7, 3), (3, 6), (9, 3),
   (28, 2), (3, 7), (7, 4), (17, 3), (3, 8),
   (9, 4), (7, 5), (3, 9), (28, 3), (3, 10),
   (9, 5), (17, 4), (7, 6), (3, 11), (3, 12),
   (9, 6), (28, 4), (7, 7), (17, 5), (3, 13),
   (3, 14), (9, 7), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 503 + 51 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     50, 46, 52, 51, 47, 53, 85, 97, 131, 54, 86, 60,
     55, 87, 61, 93, 101, 135, 62, 94, 102, 63, 95, 103,
     113, 109, 143, 149, 114, 110, 116, 115, 111, 117, 151, 163,
     157, 118, 197, 124, 119, 166, 125, 159, 167, 177, 126, 205,
     268, 127, 174, 180, 179, 175, 181, 213, 225, 275, 182, 214,
     188, 183, 215, 189]
  , [     221, 229, 279, 190, 222, 230, 191, 223, 231, 241, 237, 287,
     295, 242, 238, 244, 243, 239, 245, 308, 307, 303, 246, 341,
     252, 247, 310, 253, 316, 311, 343, 254, 349, 357, 255, 318,
     350, 358, 319, 351, 359, 369, 365, 399, 405, 370, 366, 372,
     371, 367, 373, 407, 419, 413, 374, 453, 380, 375, 422, 381,
     415, 423, 433, 382]
  , [     461, 780, 383, 430, 436, 435, 431, 437, 469, 481, 787, 438,
     470, 444, 439, 471, 445, 477, 485, 791, 446, 478, 486, 447,
     479, 487, 497, 493, 799, 807, 498, 494, 500, 499, 495, 501,
     820, 819, 815, 502, 853, 508, 503, 822, 509, 828, 823, 855,
     510, 861, 869, 511, 830, 862, 870, 831, 863, 871, 881, 877,
     911, 917, 882, 878]
  , [     884, 883, 879, 885, 919, 931, 925, 886, 965, 892, 887, 934,
     893, 927, 935, 945, 894, 973, 1036, 895, 942, 948, 947, 943,
     949, 981, 993, 1043, 950, 982, 956, 951, 983, 957, 989, 997,
     1047, 958, 990, 998, 959, 991, 999, 1009, 1005, 1055, 1063, 1010,
     1006, 1012, 1011, 1007, 1013, 1076, 1075, 1071, 1014, 1109, 1020, 1015,
     1078, 1021, 1084, 1079]
  , [     1111, 1022, 1117, 1125, 1023, 1086, 1118, 1126, 1087, 1119, 1127, 1137,
     1133, 1167, 1173, 1138, 1134, 1140, 1139, 1135, 1141, 1175, 1187, 1181,
     1142, 1221, 1148, 1143, 1190, 1149, 1183, 1191, 1201, 1150, 1229, 1292,
     1151, 1198, 1204, 1203, 1199, 1205, 1237, 1249, 1299, 1206, 1238, 1212,
     1207, 1239, 1213, 1245, 1253, 1303, 1214, 1246, 1254, 1215, 1247, 1255,
     1265, 1261, 1311, 1319]
  , [     1266, 1262, 1268, 1267, 1263, 1269, 1332, 1331, 1327, 1270, 1365, 1276,
     1271, 1334, 1277, 1340, 1335, 1367, 1278, 1373, 1381, 1279, 1342, 1374,
     1382, 1343, 1375, 1383, 1393, 1389, 1423, 1429, 1394, 1390, 1396, 1395,
     1391, 1397, 1431, 1443, 1437, 1398, 1477, 1404, 1399, 1446, 1405, 1439,
     1447, 1457, 1406, 1485, 1804, 1407, 1454, 1460, 1459, 1455, 1461, 1493,
     1505, 1811, 1462, 1494]
  , [     1468, 1463, 1495, 1469, 1501, 1509, 1815, 1470, 1502, 1510, 1471, 1503,
     1511, 1521, 1517, 1823, 1831, 1522, 1518, 1524, 1523, 1519, 1525, 1844,
     1843, 1839, 1526, 1877, 1532, 1527, 1846, 1533, 1852, 1847, 1879, 1534,
     1885, 1893, 1535, 1854, 1886, 1894, 1855, 1887, 1895, 1905, 1901, 1935,
     1941, 1906, 1902, 1908, 1907, 1903, 1909, 1943, 1955, 1949, 1910, 1989,
     1916, 1911, 1958, 1917]
  , [     1951, 1959, 1969, 1918, 1997]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 453,
    maskSum lsU (getMask i) = i + 51 := by decide

theorem M_ok : ∀ i ∈ Finset.range 453,
    maskSum lsU (getMask i) = i + 51 := by
  intro i hi
  have hi' : i < 453 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 51 ≤ n → n ≤ 503 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 51), ?_⟩
  have h := M_ok (n - 51) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 51 ≤ n → n + 51 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 51 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 51 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (51 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791728
