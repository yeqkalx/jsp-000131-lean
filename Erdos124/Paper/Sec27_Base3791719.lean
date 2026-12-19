import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 17, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 17, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `444` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·51 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791719

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 17, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 51

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (17, 1),
   (19, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (17, 1),
   (19, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (3, 5), (17, 2), (7, 3), (19, 2), (3, 6),
   (9, 3), (3, 7), (7, 4), (17, 3), (3, 8),
   (9, 4), (19, 3), (7, 5), (3, 9), (3, 10),
   (9, 5), (17, 4), (7, 6), (19, 4), (3, 11),
   (3, 12), (9, 6), (7, 7), (17, 5), (3, 13),
   (19, 5), (3, 14), (9, 7), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 494 + 51 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     82, 54, 84, 60, 55, 85, 61, 101, 131, 86, 62, 92,
     87, 63, 93, 113, 109, 135, 94, 114, 110, 95, 115, 111,
     117, 147, 143, 149, 118, 165, 124, 119, 194, 125, 151, 172,
     157, 126, 173, 260, 127, 178, 174, 159, 179, 175, 181, 225,
     268, 210, 182, 212, 188, 183, 213, 189, 229, 275, 214, 190,
     220, 215, 191, 221]
  , [     241, 237, 279, 222, 242, 238, 223, 243, 239, 245, 302, 287,
     307, 246, 309, 252, 247, 338, 253, 340, 316, 311, 254, 317,
     357, 255, 342, 318, 348, 343, 319, 349, 369, 365, 391, 350,
     370, 366, 351, 371, 367, 373, 403, 399, 405, 374, 421, 380,
     375, 450, 381, 407, 428, 413, 382, 429, 772, 383, 434, 430,
     415, 435, 431, 437]
  , [     481, 780, 466, 438, 468, 444, 439, 469, 445, 485, 787, 470,
     446, 476, 471, 447, 477, 497, 493, 791, 478, 498, 494, 479,
     499, 495, 501, 814, 799, 819, 502, 821, 508, 503, 850, 509,
     852, 828, 823, 510, 829, 869, 511, 854, 830, 860, 855, 831,
     861, 881, 877, 903, 862, 882, 878, 863, 883, 879, 885, 915,
     911, 917, 886, 933]
  , [     892, 887, 962, 893, 919, 940, 925, 894, 941, 1028, 895, 946,
     942, 927, 947, 943, 949, 993, 1036, 978, 950, 980, 956, 951,
     981, 957, 997, 1043, 982, 958, 988, 983, 959, 989, 1009, 1005,
     1047, 990, 1010, 1006, 991, 1011, 1007, 1013, 1070, 1055, 1075, 1014,
     1077, 1020, 1015, 1106, 1021, 1108, 1084, 1079, 1022, 1085, 1125, 1023,
     1110, 1086, 1116, 1111]
  , [     1087, 1117, 1137, 1133, 1159, 1118, 1138, 1134, 1119, 1139, 1135, 1141,
     1171, 1167, 1173, 1142, 1189, 1148, 1143, 1218, 1149, 1175, 1196, 1181,
     1150, 1197, 1284, 1151, 1202, 1198, 1183, 1203, 1199, 1205, 1249, 1292,
     1234, 1206, 1236, 1212, 1207, 1237, 1213, 1253, 1299, 1238, 1214, 1244,
     1239, 1215, 1245, 1265, 1261, 1303, 1246, 1266, 1262, 1247, 1267, 1263,
     1269, 1326, 1311, 1331]
  , [     1270, 1333, 1276, 1271, 1362, 1277, 1364, 1340, 1335, 1278, 1341, 1381,
     1279, 1366, 1342, 1372, 1367, 1343, 1373, 1393, 1389, 1415, 1374, 1394,
     1390, 1375, 1395, 1391, 1397, 1427, 1423, 1429, 1398, 1445, 1404, 1399,
     1474, 1405, 1431, 1452, 1437, 1406, 1453, 1796, 1407, 1458, 1454, 1439,
     1459, 1455, 1461, 1505, 1804, 1490, 1462, 1492, 1468, 1463, 1493, 1469,
     1509, 1811, 1494, 1470]
  , [     1500, 1495, 1471, 1501, 1521, 1517, 1815, 1502, 1522, 1518, 1503, 1523,
     1519, 1525, 1838, 1823, 1843, 1526, 1845, 1532, 1527, 1874, 1533, 1876,
     1852, 1847, 1534, 1853, 1893, 1535, 1878, 1854, 1884, 1879, 1855, 1885,
     1905, 1901, 1927, 1886, 1906, 1902, 1887, 1907, 1903, 1909, 1939, 1935,
     1941, 1910, 1957, 1916, 1911, 1986, 1917, 1943, 1964, 1949, 1918, 1965]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 444,
    maskSum lsU (getMask i) = i + 51 := by decide

theorem M_ok : ∀ i ∈ Finset.range 444,
    maskSum lsU (getMask i) = i + 51 := by
  intro i hi
  have hi' : i < 444 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 51 ≤ n → n ≤ 494 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base3791719
