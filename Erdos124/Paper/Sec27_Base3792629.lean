import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 26, 29}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 26, 29}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `483` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·41 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3792629

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 26, 29}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 41

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (26, 1),
   (3, 3), (29, 1), (7, 2), (3, 4), (9, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (26, 1),
   (3, 3), (29, 1), (7, 2), (3, 4), (9, 2),
   (3, 5), (7, 3), (26, 2), (3, 6), (9, 3),
   (29, 2), (3, 7), (7, 4), (3, 8), (9, 4),
   (7, 5), (26, 3), (3, 9), (29, 3), (3, 10),
   (9, 5), (7, 6), (3, 11), (26, 4), (3, 12),
   (9, 6), (29, 4), (7, 7), (3, 13), (3, 14),
   (9, 7), (7, 8), (26, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 523 + 41 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     69, 22, 38, 28, 23, 39, 29, 45, 128, 77, 30, 46,
     48, 31, 47, 49, 79, 81, 97, 50, 133, 52, 51, 84,
     53, 99, 85, 101, 54, 141, 60, 55, 92, 61, 103, 93,
     109, 62, 161, 94, 63, 112, 95, 111, 113, 163, 149, 165,
     114, 197, 116, 115, 156, 117, 167, 157, 173, 118, 205, 124,
     119, 176, 125, 175]
  , [     177, 207, 126, 225, 178, 127, 180, 179, 212, 181, 227, 213,
     229, 182, 277, 188, 183, 220, 189, 231, 221, 237, 190, 285,
     222, 191, 240, 223, 239, 241, 287, 303, 305, 242, 337, 244,
     243, 389, 245, 307, 340, 309, 246, 341, 252, 247, 397, 253,
     311, 348, 317, 254, 349, 365, 255, 417, 350, 319, 368, 351,
     367, 369, 419, 405]
  , [     421, 370, 453, 372, 371, 412, 373, 423, 413, 429, 374, 461,
     380, 375, 432, 381, 431, 433, 463, 382, 481, 434, 383, 436,
     435, 468, 437, 483, 469, 485, 438, 789, 444, 439, 476, 445,
     487, 477, 493, 446, 797, 478, 447, 496, 479, 495, 497, 799,
     815, 817, 498, 849, 500, 499, 901, 501, 819, 852, 821, 502,
     853, 508, 503, 909]
  , [     509, 823, 860, 829, 510, 861, 877, 511, 929, 862, 831, 880,
     863, 879, 881, 931, 917, 933, 882, 965, 884, 883, 924, 885,
     935, 925, 941, 886, 973, 892, 887, 944, 893, 943, 945, 975,
     894, 993, 946, 895, 948, 947, 980, 949, 995, 981, 997, 950,
     1045, 956, 951, 988, 957, 999, 989, 1005, 958, 1053, 990, 959,
     1008, 991, 1007, 1009]
  , [     1055, 1071, 1073, 1010, 1105, 1012, 1011, 1157, 1013, 1075, 1108, 1077,
     1014, 1109, 1020, 1015, 1165, 1021, 1079, 1116, 1085, 1022, 1117, 1133,
     1023, 1185, 1118, 1087, 1136, 1119, 1135, 1137, 1187, 1173, 1189, 1138,
     1221, 1140, 1139, 1180, 1141, 1191, 1181, 1197, 1142, 1229, 1148, 1143,
     1200, 1149, 1199, 1201, 1231, 1150, 1249, 1202, 1151, 1204, 1203, 1236,
     1205, 1251, 1237, 1253]
  , [     1206, 1301, 1212, 1207, 1244, 1213, 1255, 1245, 1261, 1214, 1309, 1246,
     1215, 1264, 1247, 1263, 1265, 1311, 1327, 1329, 1266, 1361, 1268, 1267,
     1413, 1269, 1331, 1364, 1333, 1270, 1365, 1276, 1271, 1421, 1277, 1335,
     1372, 1341, 1278, 1373, 1389, 1279, 1441, 1374, 1343, 1392, 1375, 1391,
     1393, 1443, 1429, 1445, 1394, 1477, 1396, 1395, 1436, 1397, 1447, 1437,
     1453, 1398, 1485, 1404]
  , [     1399, 1456, 1405, 1455, 1457, 1487, 1406, 1505, 1458, 1407, 1460, 1459,
     1492, 1461, 1507, 1493, 1509, 1462, 1813, 1468, 1463, 1500, 1469, 1511,
     1501, 1517, 1470, 1821, 1502, 1471, 1520, 1503, 1519, 1521, 1823, 1839,
     1841, 1522, 1873, 1524, 1523, 1925, 1525, 1843, 1876, 1845, 1526, 1877,
     1532, 1527, 1933, 1533, 1847, 1884, 1853, 1534, 1885, 1901, 1535, 1953,
     1886, 1855, 1904, 1887]
  , [     1903, 1905, 1955, 1941, 1957, 1906, 1989, 1908, 1907, 1948, 1909, 1959,
     1949, 1965, 1910, 1997, 1916, 1911, 1968, 1917, 1967, 1969, 1999, 1918,
     2017, 1970, 1919, 1972, 1971, 2004, 1973, 2019, 2005, 2021, 1974]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 483,
    maskSum lsU (getMask i) = i + 41 := by decide

theorem M_ok : ∀ i ∈ Finset.range 483,
    maskSum lsU (getMask i) = i + 41 := by
  intro i hi
  have hi' : i < 483 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 41 ≤ n → n ≤ 523 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base3792629
