import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 7, 9}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 7, 9}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `417` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·54 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3679

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 7, 9}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 54

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (7, 1), (3, 2), (9, 1),
   (3, 3), (6, 2), (7, 2), (3, 4), (9, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (7, 1), (3, 2), (9, 1),
   (3, 3), (6, 2), (7, 2), (3, 4), (9, 2),
   (6, 3), (3, 5), (7, 3), (3, 6), (9, 3),
   (6, 4), (3, 7), (7, 4), (3, 8), (9, 4),
   (6, 5), (7, 5), (3, 9), (6, 6), (3, 10),
   (9, 5), (7, 6), (3, 11), (6, 7), (3, 12),
   (9, 6), (7, 7), (3, 13), (6, 8), (3, 14),
   (9, 7), (7, 8), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 470 + 54 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     59, 61, 132, 89, 62, 133, 90, 63, 134, 91, 93, 135,
     97, 94, 141, 98, 95, 142, 99, 101, 143, 105, 102, 157,
     106, 103, 158, 107, 109, 159, 121, 110, 165, 122, 111, 166,
     123, 125, 167, 265, 126, 173, 266, 127, 174, 267, 186, 175,
     281, 187, 189, 282, 217, 190, 283, 218, 191, 289, 219, 221,
     290, 225, 222, 291]
  , [     226, 223, 297, 227, 229, 298, 233, 230, 299, 234, 231, 313,
     235, 237, 314, 249, 238, 315, 250, 239, 345, 251, 253, 346,
     319, 254, 347, 349, 255, 353, 350, 397, 354, 351, 398, 355,
     357, 399, 361, 358, 413, 362, 359, 414, 363, 365, 415, 377,
     366, 421, 378, 367, 422, 379, 381, 423, 777, 382, 429, 778,
     383, 430, 779, 442]
  , [     431, 793, 443, 445, 794, 473, 446, 795, 474, 447, 801, 475,
     477, 802, 481, 478, 803, 482, 479, 809, 483, 485, 810, 489,
     486, 811, 490, 487, 825, 491, 493, 826, 505, 494, 827, 506,
     495, 857, 507, 509, 858, 831, 510, 859, 861, 511, 865, 862,
     909, 866, 863, 910, 867, 869, 911, 873, 870, 925, 874, 871,
     926, 875, 877, 927]
  , [     889, 878, 933, 890, 879, 934, 891, 893, 935, 1065, 894, 941,
     1066, 895, 942, 1067, 954, 943, 1081, 955, 957, 1082, 985, 958,
     1083, 986, 959, 1113, 987, 989, 1114, 993, 990, 1115, 994, 991,
     1121, 995, 997, 1122, 1001, 998, 1123, 1002, 999, 1129, 1003, 1005,
     1130, 1017, 1006, 1131, 1018, 1007, 1145, 1019, 1021, 1146, 1135, 1022,
     1147, 1149, 1023, 1289]
  , [     1150, 1197, 1290, 1151, 1198, 1291, 1210, 1199, 1305, 1211, 1213, 1306,
     1241, 1214, 1307, 1242, 1215, 1313, 1243, 1245, 1314, 1249, 1246, 1315,
     1250, 1247, 1321, 1251, 1253, 1322, 1257, 1254, 1323, 1258, 1255, 1337,
     1259, 1261, 1338, 1273, 1262, 1339, 1274, 1263, 1369, 1275, 1277, 1370,
     1343, 1278, 1371, 1373, 1279, 1377, 1374, 1421, 1378, 1375, 1422, 1379,
     1381, 1423, 1385, 1382]
  , [     1437, 1386, 1383, 1438, 1387, 1389, 1439, 1401, 1390, 1445, 1402, 1391,
     1446, 1403, 1405, 1447, 1801, 1406, 1453, 1802, 1407, 1454, 1803, 1466,
     1455, 1817, 1467, 1469, 1818, 1497, 1470, 1819, 1498, 1471, 1825, 1499,
     1501, 1826, 1505, 1502, 1827, 1506, 1503, 1833, 1507, 1509, 1834, 1513,
     1510, 1835, 1514, 1511, 1849, 1515, 1517, 1850, 1529, 1518, 1851, 1530,
     1519, 1881, 1531, 1533]
  , [     1882, 1855, 1534, 1883, 1885, 1535, 1889, 1886, 1933, 1890, 1887, 1934,
     1891, 1893, 1935, 1897, 1894, 1949, 1898, 1895, 1950, 1899, 1901, 1951,
     1913, 1902, 1957, 1914, 1903, 1958, 1915, 1917, 1959]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 417,
    maskSum lsU (getMask i) = i + 54 := by decide

theorem M_ok : ∀ i ∈ Finset.range 417,
    maskSum lsU (getMask i) = i + 54 := by
  intro i hi
  have hi' : i < 417 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 54 ≤ n → n ≤ 470 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 54), ?_⟩
  have h := M_ok (n - 54) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 54 ≤ n → n + 54 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 54 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 54 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (54 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3679
