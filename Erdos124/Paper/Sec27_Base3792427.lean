import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 24, 27}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 24, 27}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `417` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·72 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3792427

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 24, 27}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 72

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (24, 1),
   (3, 3), (27, 1), (7, 2), (3, 4), (9, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (24, 1),
   (3, 3), (27, 1), (7, 2), (3, 4), (9, 2),
   (3, 5), (7, 3), (24, 2), (3, 6), (9, 3),
   (27, 2), (3, 7), (7, 4), (3, 8), (9, 4),
   (24, 3), (7, 5), (3, 9), (27, 3), (3, 10),
   (9, 5), (7, 6), (3, 11), (24, 4), (3, 12),
   (9, 6), (27, 4), (7, 7), (3, 13), (3, 14),
   (9, 7), (7, 8), (24, 5), (3, 15), (27, 5)]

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
  [ [     61, 103, 142, 109, 62, 143, 112, 63, 146, 113, 111, 147,
     257, 114, 163, 116, 115, 150, 117, 156, 151, 261, 118, 167,
     124, 119, 158, 125, 176, 159, 269, 126, 175, 272, 127, 178,
     273, 180, 179, 289, 181, 227, 276, 229, 182, 277, 188, 183,
     293, 189, 231, 284, 237, 190, 285, 240, 191, 301, 241, 239,
     304, 287, 242, 305]
  , [     244, 243, 353, 245, 387, 308, 307, 246, 309, 252, 247, 357,
     253, 391, 316, 311, 254, 317, 359, 255, 365, 318, 399, 368,
     319, 402, 369, 367, 403, 769, 370, 419, 372, 371, 406, 373,
     412, 407, 773, 374, 423, 380, 375, 414, 381, 432, 415, 781,
     382, 431, 784, 383, 434, 785, 436, 435, 801, 437, 483, 788,
     485, 438, 789, 444]
  , [     439, 805, 445, 487, 796, 493, 446, 797, 496, 447, 813, 497,
     495, 816, 799, 498, 817, 500, 499, 865, 501, 899, 820, 819,
     502, 821, 508, 503, 869, 509, 903, 828, 823, 510, 829, 871,
     511, 877, 830, 911, 880, 831, 914, 881, 879, 915, 1025, 882,
     931, 884, 883, 918, 885, 924, 919, 1029, 886, 935, 892, 887,
     926, 893, 944, 927]
  , [     1037, 894, 943, 1040, 895, 946, 1041, 948, 947, 1057, 949, 995,
     1044, 997, 950, 1045, 956, 951, 1061, 957, 999, 1052, 1005, 958,
     1053, 1008, 959, 1069, 1009, 1007, 1072, 1055, 1010, 1073, 1012, 1011,
     1121, 1013, 1155, 1076, 1075, 1014, 1077, 1020, 1015, 1125, 1021, 1159,
     1084, 1079, 1022, 1085, 1127, 1023, 1133, 1086, 1167, 1136, 1087, 1170,
     1137, 1135, 1171, 1281]
  , [     1138, 1187, 1140, 1139, 1174, 1141, 1180, 1175, 1285, 1142, 1191, 1148,
     1143, 1182, 1149, 1200, 1183, 1293, 1150, 1199, 1296, 1151, 1202, 1297,
     1204, 1203, 1313, 1205, 1251, 1300, 1253, 1206, 1301, 1212, 1207, 1317,
     1213, 1255, 1308, 1261, 1214, 1309, 1264, 1215, 1325, 1265, 1263, 1328,
     1311, 1266, 1329, 1268, 1267, 1377, 1269, 1411, 1332, 1331, 1270, 1333,
     1276, 1271, 1381, 1277]
  , [     1415, 1340, 1335, 1278, 1341, 1383, 1279, 1389, 1342, 1423, 1392, 1343,
     1426, 1393, 1391, 1427, 1793, 1394, 1443, 1396, 1395, 1430, 1397, 1436,
     1431, 1797, 1398, 1447, 1404, 1399, 1438, 1405, 1456, 1439, 1805, 1406,
     1455, 1808, 1407, 1458, 1809, 1460, 1459, 1825, 1461, 1507, 1812, 1509,
     1462, 1813, 1468, 1463, 1829, 1469, 1511, 1820, 1517, 1470, 1821, 1520,
     1471, 1837, 1521, 1519]
  , [     1840, 1823, 1522, 1841, 1524, 1523, 1889, 1525, 1923, 1844, 1843, 1526,
     1845, 1532, 1527, 1893, 1533, 1927, 1852, 1847, 1534, 1853, 1895, 1535,
     1901, 1854, 1935, 1904, 1855, 1938, 1905, 1903, 1939]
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

end Erdos124.Paper.Base3792427
