import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 22, 30}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 22, 30}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `416` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·73 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3792230

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 22, 30}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 73

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (22, 1),
   (3, 3), (30, 1), (7, 2), (3, 4), (9, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (22, 1),
   (3, 3), (30, 1), (7, 2), (3, 4), (9, 2),
   (3, 5), (7, 3), (22, 2), (3, 6), (9, 3),
   (30, 2), (3, 7), (7, 4), (3, 8), (9, 4),
   (22, 3), (7, 5), (3, 9), (30, 3), (3, 10),
   (9, 5), (7, 6), (3, 11), (22, 4), (3, 12),
   (9, 6), (30, 4), (7, 7), (3, 13), (3, 14),
   (9, 7), (22, 5), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 488 + 73 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     93, 62, 108, 103, 63, 109, 112, 95, 147, 110, 149, 257,
     111, 114, 150, 116, 115, 151, 117, 157, 261, 172, 118, 158,
     124, 119, 159, 125, 174, 269, 272, 126, 178, 224, 127, 179,
     225, 181, 211, 276, 213, 182, 228, 188, 183, 229, 189, 215,
     284, 221, 190, 236, 231, 191, 237, 240, 223, 304, 238, 333,
     302, 239, 242, 303]
  , [     244, 243, 308, 245, 353, 309, 339, 246, 341, 252, 247, 316,
     253, 357, 317, 343, 254, 349, 318, 255, 359, 319, 365, 368,
     351, 403, 366, 405, 769, 367, 370, 406, 372, 371, 407, 373,
     413, 773, 428, 374, 414, 380, 375, 415, 381, 430, 781, 784,
     382, 434, 480, 383, 435, 481, 437, 467, 788, 469, 438, 484,
     444, 439, 485, 445]
  , [     471, 796, 477, 446, 492, 487, 447, 493, 496, 479, 816, 494,
     845, 814, 495, 498, 815, 500, 499, 820, 501, 865, 821, 851,
     502, 853, 508, 503, 828, 509, 869, 829, 855, 510, 861, 830,
     511, 871, 831, 877, 880, 863, 915, 878, 917, 1025, 879, 882,
     918, 884, 883, 919, 885, 925, 1029, 940, 886, 926, 892, 887,
     927, 893, 942, 1037]
  , [     1040, 894, 946, 992, 895, 947, 993, 949, 979, 1044, 981, 950,
     996, 956, 951, 997, 957, 983, 1052, 989, 958, 1004, 999, 959,
     1005, 1008, 991, 1072, 1006, 1101, 1070, 1007, 1010, 1071, 1012, 1011,
     1076, 1013, 1121, 1077, 1107, 1014, 1109, 1020, 1015, 1084, 1021, 1125,
     1085, 1111, 1022, 1117, 1086, 1023, 1127, 1087, 1133, 1136, 1119, 1171,
     1134, 1173, 1281, 1135]
  , [     1138, 1174, 1140, 1139, 1175, 1141, 1181, 1285, 1196, 1142, 1182, 1148,
     1143, 1183, 1149, 1198, 1293, 1296, 1150, 1202, 1248, 1151, 1203, 1249,
     1205, 1235, 1300, 1237, 1206, 1252, 1212, 1207, 1253, 1213, 1239, 1308,
     1245, 1214, 1260, 1255, 1215, 1261, 1264, 1247, 1328, 1262, 1357, 1326,
     1263, 1266, 1327, 1268, 1267, 1332, 1269, 1377, 1333, 1363, 1270, 1365,
     1276, 1271, 1340, 1277]
  , [     1381, 1341, 1367, 1278, 1373, 1342, 1279, 1383, 1343, 1389, 1392, 1375,
     1427, 1390, 1429, 1793, 1391, 1394, 1430, 1396, 1395, 1431, 1397, 1437,
     1797, 1452, 1398, 1438, 1404, 1399, 1439, 1405, 1454, 1805, 1808, 1406,
     1458, 1504, 1407, 1459, 1505, 1461, 1491, 1812, 1493, 1462, 1508, 1468,
     1463, 1509, 1469, 1495, 1820, 1501, 1470, 1516, 1511, 1471, 1517, 1520,
     1503, 1840, 1518, 1869]
  , [     1838, 1519, 1522, 1839, 1524, 1523, 1844, 1525, 1889, 1845, 1875, 1526,
     1877, 1532, 1527, 1852, 1533, 1893, 1853, 1879, 1534, 1885, 1854, 1535,
     1895, 1855, 1901, 1904, 1887, 1939, 1902, 1941]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 416,
    maskSum lsU (getMask i) = i + 73 := by decide

theorem M_ok : ∀ i ∈ Finset.range 416,
    maskSum lsU (getMask i) = i + 73 := by
  intro i hi
  have hi' : i < 416 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 73 ≤ n → n ≤ 488 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 73), ?_⟩
  have h := M_ok (n - 73) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 73 ≤ n → n + 73 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 73 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 73 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (73 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3792230
