import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 8, 9}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 8, 9}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `417` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·62 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3689

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 8, 9}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 62

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (8, 1), (3, 2), (9, 1),
   (3, 3), (6, 2), (8, 2), (3, 4), (9, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (8, 1), (3, 2), (9, 1),
   (3, 3), (6, 2), (8, 2), (3, 4), (9, 2),
   (6, 3), (3, 5), (8, 3), (3, 6), (9, 3),
   (6, 4), (3, 7), (8, 4), (3, 8), (9, 4),
   (6, 5), (3, 9), (8, 5), (6, 6), (3, 10),
   (9, 5), (3, 11), (8, 6), (6, 7), (3, 12),
   (9, 6), (3, 13), (6, 8), (8, 7), (3, 14),
   (9, 7), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 478 + 62 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     63, 91, 128, 93, 97, 129, 94, 98, 130, 95, 99, 131,
     101, 105, 137, 102, 106, 138, 103, 107, 139, 109, 121, 153,
     110, 122, 154, 111, 123, 155, 125, 157, 161, 126, 158, 162,
     127, 159, 163, 269, 165, 169, 270, 166, 170, 271, 167, 171,
     285, 173, 185, 286, 174, 186, 287, 175, 187, 293, 189, 217,
     294, 190, 218, 295]
  , [     191, 219, 301, 221, 225, 302, 222, 226, 303, 223, 227, 317,
     229, 233, 318, 230, 234, 319, 231, 235, 349, 237, 249, 350,
     238, 250, 351, 239, 251, 357, 253, 393, 358, 254, 394, 359,
     255, 395, 365, 377, 409, 366, 378, 410, 367, 379, 411, 381,
     413, 417, 382, 414, 418, 383, 415, 419, 781, 421, 425, 782,
     422, 426, 783, 423]
  , [     427, 797, 429, 441, 798, 430, 442, 799, 431, 443, 805, 445,
     473, 806, 446, 474, 807, 447, 475, 813, 477, 481, 814, 478,
     482, 815, 479, 483, 829, 485, 489, 830, 486, 490, 831, 487,
     491, 861, 493, 505, 862, 494, 506, 863, 495, 507, 869, 509,
     905, 870, 510, 906, 871, 511, 907, 877, 889, 921, 878, 890,
     922, 879, 891, 923]
  , [     893, 925, 929, 894, 926, 930, 895, 927, 931, 1069, 933, 937,
     1070, 934, 938, 1071, 935, 939, 1085, 941, 953, 1086, 942, 954,
     1087, 943, 955, 1117, 957, 985, 1118, 958, 986, 1119, 959, 987,
     1125, 989, 993, 1126, 990, 994, 1127, 991, 995, 1133, 997, 1001,
     1134, 998, 1002, 1135, 999, 1003, 1149, 1005, 1017, 1150, 1006, 1018,
     1151, 1007, 1019, 1293]
  , [     1021, 1193, 1294, 1022, 1194, 1295, 1023, 1195, 1309, 1197, 1209, 1310,
     1198, 1210, 1311, 1199, 1211, 1317, 1213, 1241, 1318, 1214, 1242, 1319,
     1215, 1243, 1325, 1245, 1249, 1326, 1246, 1250, 1327, 1247, 1251, 1341,
     1253, 1257, 1342, 1254, 1258, 1343, 1255, 1259, 1373, 1261, 1273, 1374,
     1262, 1274, 1375, 1263, 1275, 1381, 1277, 1417, 1382, 1278, 1418, 1383,
     1279, 1419, 1389, 1401]
  , [     1433, 1390, 1402, 1434, 1391, 1403, 1435, 1405, 1437, 1441, 1406, 1438,
     1442, 1407, 1439, 1443, 1805, 1445, 1449, 1806, 1446, 1450, 1807, 1447,
     1451, 1821, 1453, 1465, 1822, 1454, 1466, 1823, 1455, 1467, 1829, 1469,
     1497, 1830, 1470, 1498, 1831, 1471, 1499, 1837, 1501, 1505, 1838, 1502,
     1506, 1839, 1503, 1507, 1853, 1509, 1513, 1854, 1510, 1514, 1855, 1511,
     1515, 1885, 1517, 1529]
  , [     1886, 1518, 1530, 1887, 1519, 1531, 1893, 1533, 1929, 1894, 1534, 1930,
     1895, 1535, 1931, 1901, 1913, 1945, 1902, 1914, 1946, 1903, 1915, 1947,
     1917, 1949, 1953, 1918, 1950, 1954, 1919, 1951, 1955]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 417,
    maskSum lsU (getMask i) = i + 62 := by decide

theorem M_ok : ∀ i ∈ Finset.range 417,
    maskSum lsU (getMask i) = i + 62 := by
  intro i hi
  have hi' : i < 417 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 62 ≤ n → n ≤ 478 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 62), ?_⟩
  have h := M_ok (n - 62) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 62 ≤ n → n + 62 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 62 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 62 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (62 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3689
