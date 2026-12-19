import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 21, 30}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 21, 30}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `417` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·72 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3792130

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 21, 30}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 72

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (21, 1),
   (3, 3), (30, 1), (7, 2), (3, 4), (9, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (21, 1),
   (3, 3), (30, 1), (7, 2), (3, 4), (9, 2),
   (3, 5), (7, 3), (21, 2), (3, 6), (9, 3),
   (30, 2), (3, 7), (7, 4), (3, 8), (9, 4),
   (21, 3), (7, 5), (3, 9), (30, 3), (3, 10),
   (9, 5), (7, 6), (3, 11), (21, 4), (3, 12),
   (9, 6), (30, 4), (7, 7), (3, 13), (21, 5),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 488 + 72 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     93, 62, 142, 108, 63, 143, 109, 95, 147, 113, 110, 162,
     257, 111, 150, 116, 115, 151, 117, 157, 166, 261, 118, 158,
     124, 119, 159, 125, 177, 174, 269, 126, 175, 273, 127, 179,
     288, 181, 211, 276, 213, 182, 277, 188, 183, 292, 189, 215,
     284, 221, 190, 285, 236, 191, 300, 237, 223, 301, 241, 238,
     305, 302, 239, 337]
  , [     244, 243, 308, 245, 387, 309, 339, 246, 341, 252, 247, 316,
     253, 391, 317, 343, 254, 349, 318, 255, 364, 319, 399, 365,
     351, 403, 369, 366, 418, 769, 367, 406, 372, 371, 407, 373,
     413, 422, 773, 374, 414, 380, 375, 415, 381, 433, 430, 781,
     382, 431, 785, 383, 435, 800, 437, 467, 788, 469, 438, 789,
     444, 439, 804, 445]
  , [     471, 796, 477, 446, 797, 492, 447, 812, 493, 479, 813, 497,
     494, 817, 814, 495, 849, 500, 499, 820, 501, 899, 821, 851,
     502, 853, 508, 503, 828, 509, 903, 829, 855, 510, 861, 830,
     511, 876, 831, 911, 877, 863, 915, 881, 878, 930, 1025, 879,
     918, 884, 883, 919, 885, 925, 934, 1029, 886, 926, 892, 887,
     927, 893, 945, 942]
  , [     1037, 894, 943, 1041, 895, 947, 1056, 949, 979, 1044, 981, 950,
     1045, 956, 951, 1060, 957, 983, 1052, 989, 958, 1053, 1004, 959,
     1068, 1005, 991, 1069, 1009, 1006, 1073, 1070, 1007, 1105, 1012, 1011,
     1076, 1013, 1155, 1077, 1107, 1014, 1109, 1020, 1015, 1084, 1021, 1159,
     1085, 1111, 1022, 1117, 1086, 1023, 1132, 1087, 1167, 1133, 1119, 1171,
     1137, 1134, 1186, 1281]
  , [     1135, 1174, 1140, 1139, 1175, 1141, 1181, 1190, 1285, 1142, 1182, 1148,
     1143, 1183, 1149, 1201, 1198, 1293, 1150, 1199, 1297, 1151, 1203, 1312,
     1205, 1235, 1300, 1237, 1206, 1301, 1212, 1207, 1316, 1213, 1239, 1308,
     1245, 1214, 1309, 1260, 1215, 1324, 1261, 1247, 1325, 1265, 1262, 1329,
     1326, 1263, 1361, 1268, 1267, 1332, 1269, 1411, 1333, 1363, 1270, 1365,
     1276, 1271, 1340, 1277]
  , [     1415, 1341, 1367, 1278, 1373, 1342, 1279, 1388, 1343, 1423, 1389, 1375,
     1427, 1393, 1390, 1442, 1793, 1391, 1430, 1396, 1395, 1431, 1397, 1437,
     1446, 1797, 1398, 1438, 1404, 1399, 1439, 1405, 1457, 1454, 1805, 1406,
     1455, 1809, 1407, 1459, 1824, 1461, 1491, 1812, 1493, 1462, 1813, 1468,
     1463, 1828, 1469, 1495, 1820, 1501, 1470, 1821, 1516, 1471, 1836, 1517,
     1503, 1837, 1521, 1518]
  , [     1841, 1838, 1519, 1873, 1524, 1523, 1844, 1525, 1923, 1845, 1875, 1526,
     1877, 1532, 1527, 1852, 1533, 1927, 1853, 1879, 1534, 1885, 1854, 1535,
     1900, 1855, 1935, 1901, 1887, 1939, 1905, 1902, 1954]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 417,
    maskSum lsU (getMask i) = i + 72 := by decide

theorem M_ok : ∀ i ∈ Finset.range 417,
    maskSum lsU (getMask i) = i + 72 := by
  intro i hi
  have hi' : i < 417 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 72 ≤ n → n ≤ 488 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 72), ?_⟩
  have h := M_ok (n - 72) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 72 ≤ n → n + 72 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 72 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 72 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (72 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3792130
